import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s43470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753999134952) (lf 9445795892225754628108) (lf 57349)) (node (lf 1466531) (lf 702645109250031640) (lf 1062968266563715152) (lf 1466531)) (node (lf 125907840344261) (lf 9372026936926361485336) (lf 125907840344261) (lf 125907840344261)) (node (lf 1008927826794610844) (lf 747682759421771784) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 13355835527) (lf 3482023) (lf 8781713109969049321492) (lf 13355835527)) (node (lf 11611234469) (lf 819749701120606252) (lf 11611234469) (lf 11611234469)) (node (lf 7181279307) (lf 6715398563727063498796) (lf 7181279307) (lf 7181279307)) (node (lf 107598678076773038304034852) (lf 891803996086911014) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1543675923) (lf 3359031) (lf 7969876235535350530084) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 954870336271843392) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309215443) (lf 8855301942174068244526) (lf 16309215443) (lf 16309215443)) (node (lf 7315497005) (lf 1130538760896692312) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 3473755) (lf 9445795906519405789222) (lf 1253401)) (node (lf 2056347) (lf 7895909108658213191704) (lf 2056347) (lf 2056347)) (node (lf 53332287332425) (lf 9371846809433940754486) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303419347177) (lf 1071931485487300616) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1138823) (lf 70927023792239) (lf 747675607227482126) (lf 1138823)) (node (lf 1368103) (lf 954852741401444376) (lf 9445795942803289505896) (lf 1368103)) (node (lf 14430052551) (lf 7822203199355556839452) (lf 14430052551) (lf 14430052551)) (node (lf 6510338129) (lf 1130481581190922252) (lf 6510338129) (lf 6510338129))) (node (node (lf 1006739467) (lf 3277077) (lf 7969741119849947774998) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 1080958479508570156) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162629) (lf 7084369473998944649260) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 1153059504457252902) (lf 7047274535) (lf 7047274535))) (node (node (lf 46731190509573) (lf 3547567) (lf 1062939679261327396) (lf 46731190509573)) (node (lf 65424767508519) (lf 918844288233209928) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 9371900848231422787630) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856929839) (lf 9445363544462503018504) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 48932092846101) (lf 3178857) (lf 1044953867785797688) (lf 48932092846101)) (node (lf 12685058221) (lf 7527055291976643887128) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 7822338327135587500096) (lf 14564384921) (lf 14564384921)) (node (lf 7852679221) (lf 972852292208951304) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 2483134469) (lf 8658083953) (lf 9445408587055846572052) (lf 2483134469)) (node (lf 3825524745) (lf 774704902311346204) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964745) (lf 8264961085922410414108) (lf 48933166964745) (lf 48933166964745)) (node (lf 942181) (lf 1130531059349127182) (lf 942181) (lf 942181))) (node (node (lf 13758472331) (lf 3211553) (lf 1062931982679932950) (lf 13758472331)) (node (lf 1974447) (lf 918833285130903604) (lf 1974447) (lf 1974447)) (node (lf 1062970472097464516) (lf 7822338316140471222316) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1908841) (lf 891820488761327684) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235077) (lf 3195211) (lf 9445795905419894161444) (lf 117108257235077)) (node (lf 855784546461073558) (lf 1080976073842098252) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1761367) (lf 8855301945472603127860) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 9445399573259522048008) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286299) (lf 3482023) (lf 8707755023276515573828) (lf 1286299)) (node (lf 12953575599) (lf 7379517368183718068248) (lf 12953575599) (lf 12953575599)) (node (lf 1827037) (lf 8265060189303468556360) (lf 1827037) (lf 1827037)) (node (lf 69826975162423) (lf 9445804897225986129928) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1105927) (lf 17248821441) (lf 972858889278521364) (lf 1105927)) (node (lf 11745468587) (lf 954852741669879836) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 7822338307344378200092) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 90170356006948) (lf 1990891) (lf 1990891))) (node (node (lf 3154239499) (lf 3440941) (lf 8707610890496253411364) (lf 3154239499)) (node (lf 12282388627) (lf 954863182198366262) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 7527082325669036064814) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960235) (lf 1130534361642156102) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838659603) (lf 3391829) (lf 9002893904764476096550) (lf 5838659603)) (node (lf 516139) (lf 1080987068958376032) (lf 516139) (lf 516139)) (node (lf 135804653068487) (lf 8855401024664405458996) (lf 135804653068487) (lf 135804653068487)) (node (lf 70926084202601) (lf 9002749773083725561864) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 794653) (lf 3219847) (lf 9445804930211334963268) (lf 794653)) (node (lf 680003) (lf 8265042148516679974936) (lf 680003) (lf 680003)) (node (lf 6510321749) (lf 8855446073854818779212) (lf 6510321749) (lf 6510321749)) (node (lf 16577650871) (lf 7231871351402665394188) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 548869) (lf 140753864818904) (lf 6125057700878335901710) (lf 548869)) (node (lf 3557072901) (lf 878296495538143256) (lf 1153049056546455632) (lf 3557072901)) (node (lf 125907840311429) (lf 7084324429206577840156) (lf 125907840311429) (lf 125907840311429)) (node (lf 794719) (lf 1130511267736879112) (lf 794719) (lf 794719))) (node (node (lf 1122313) (lf 3211529) (lf 6125057705276382412822) (lf 1122313)) (node (lf 12684992677) (lf 864785690951942188) (lf 12684992677) (lf 12684992677)) (node (lf 15772262603) (lf 7822203208151649861676) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 972868789379727398) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 3506487) (lf 9002893903664964468772) (lf 14161191059)) (node (lf 134702322458773) (lf 1008911876090232867) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 7896107279136445759534) (lf 48933972369477) (lf 48933972369477)) (node (lf 130307900154029) (lf 1130534363923857512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48929945346069) (lf 3375457) (lf 1044942872669356088) (lf 48929945346069)) (node (lf 4362575917) (lf 6420241640352802766872) (lf 4362575917) (lf 4362575917)) (node (lf 12691792317210438565960) (lf 8855392018564662329398) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153054011731837160) (lf 882780299124572168) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1204363) (lf 14093884494345342271550) (lf 1152999578522812430) (lf 1204363)) (node (lf 56628540203047) (lf 1008895936929988632) (lf 9445804952201567518828) (lf 56628540203047)) (node (lf 14430036103) (lf 9371729701549977747484) (lf 14430036103) (lf 14430036103)) (node (lf 8657838161) (lf 1130512367516958732) (lf 8657838161) (lf 8657838161))) (node (node (lf 7453250302387237781643) (lf 3375385) (lf 1044917583901818902) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 864786796906020910) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114947140) (lf 8855256905078282829868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798663) (lf 138001997414456) (lf 7986798663) (lf 7986798663))) (node (node (lf 83418980732527781374738436) (lf 3260741) (lf 1153011673150914596) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 1008916274136809539) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307415701) (lf 8855446057362144362542) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438324271) (lf 9445372551661757775880) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48932092846089) (lf 3359083) (lf 1062977062656868408) (lf 48932092846089)) (node (lf 1564735) (lf 8855220865286147522584) (lf 1564735) (lf 1564735)) (node (lf 119311307448473) (lf 9371864829330008408128) (lf 119311307448473) (lf 119311307448473)) (node (lf 13724904574675183108148) (lf 8560262102494514708488) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630814725) (lf 70927023743041) (lf 7305649324896429572116) (lf 4630814725)) (node (lf 7046897701) (lf 810733699330375708) (lf 7046897701) (lf 7046897701)) (node (lf 44535120437257) (lf 7527136358968959959068) (lf 44535120437257) (lf 44535120437257)) (node (lf 876611) (lf 137998641856532) (lf 876611) (lf 876611))) (node (node (lf 10537246853) (lf 3178789) (lf 8707908120375079010326) (lf 10537246853)) (node (lf 1974465) (lf 1008905283517022260) (lf 1974465) (lf 1974465)) (node (lf 8707854107422429315212) (lf 9371864818334892130348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 1044942876092203076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117110136348821) (lf 3375437) (lf 891803990382542886) (lf 117110136348821)) (node (lf 1107989974220062870) (lf 1008922871206674499) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426915254295) (lf 8265042163909842763828) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114718443) (lf 8707538817509052563464) (lf 17114718443) (lf 17114718443))) (node (node (lf 1946329101) (lf 3228021) (lf 1062957271447371844) (lf 1946329101)) (node (lf 17114325167) (lf 8855256894083166552088) (lf 17114325167) (lf 17114325167)) (node (lf 1810587) (lf 8855392028460266979400) (lf 1810587) (lf 1810587)) (node (lf 13798732086116386390070) (lf 675616913677795340) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 7305793440084505690132) (lf 4764803079)) (node (lf 15772016811) (lf 963856087936163868) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 9371864809538799108124) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819))) (node (node (lf 1171595) (lf 3408175) (lf 882795691481956388) (lf 1171595)) (node (lf 31339638579237) (lf 1080963977066709046) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716473473078755400) (lf 8855247898978539700270) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040943787) (lf 138003205521488) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615582834835) (lf 3408215) (lf 1062940778772955174) (lf 100615582834835)) (node (lf 1548467) (lf 1144037463741677664) (lf 1548467) (lf 1548467)) (node (lf 8191327264458147414166) (lf 9372026952319524274228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926084186193) (lf 747672310303211528) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 4362313753) (lf 3441021) (lf 1062958370958999622) (lf 4362313753)) (node (lf 1728707) (lf 7896125281440327368728) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 8855401042256591503444) (lf 6241820749) (lf 6241820749)) (node (lf 9372058511608756486326) (lf 1152998479011184652) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 286739) (lf 8658002029) (lf 738668409583337486) (lf 286739)) (node (lf 99517413499013) (lf 864774695634100248) (lf 1153052355081388112) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 7895981168451274506268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321431) (lf 1044920334828765192) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490004103) (lf 3244301) (lf 738672807629848598) (lf 13490004103)) (node (lf 15906218125) (lf 918828887084392492) (lf 15906218125) (lf 15906218125)) (node (lf 15772246155) (lf 9371729710346070769708) (lf 15772246155) (lf 15772246155)) (node (lf 16443547845) (lf 1062940781927301158) (lf 16443547845) (lf 16443547845))) (node (node (lf 1220629) (lf 3473723) (lf 7969885242734605287460) (lf 1220629)) (node (lf 1098977826827436180) (lf 1080969474624847936) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327403610133) (lf 7822338317239982850094) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080994218402152652) (lf 1130534364192292972) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 31337759301641) (lf 3514795) (lf 1044943972181000248) (lf 31337759301641)) (node (lf 4094074909) (lf 7527046284777389129752) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509781) (lf 9371954895824997842998) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986896947) (lf 9002893888271801679880) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1597587) (lf 140204310388927) (lf 8707908115977032499214) (lf 1597587)) (node (lf 819750800901554310) (lf 1080953530968047640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 7822230220953321111580) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564942040) (lf 1130531059214909452) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 24740957888517) (lf 3473693) (lf 1153003976569323542) (lf 24740957888517)) (node (lf 16040583343) (lf 1008901980485607470) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939107644646129676) (lf 7896071249239915102252) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577798375) (lf 138004279394360) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235091) (lf 3211591) (lf 9002983975657512042532) (lf 117108257235091)) (node (lf 93696104703966975552176150) (lf 1144024269602144328) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206549) (lf 7822239241346715402292) (lf 134705007206549) (lf 134705007206549)) (node (lf 13503521126143666995246) (lf 666607515399782408) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 119307280507017) (lf 3244399) (lf 1108015258624950328) (lf 119307280507017)) (node (lf 8523358271) (lf 7379508360984463310872) (lf 8523358271) (lf 8523358271)) (node (lf 15101272217) (lf 9371900858127027437632) (lf 15101272217) (lf 15101272217)) (node (lf 16443547829) (lf 8707908112678497615880) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221568645) (lf 17249067249) (lf 9002749779680795328532) (lf 13221568645)) (node (lf 1333122668064718884) (lf 864776894858919964) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 57730333810761) (lf 8855301932278463594524) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925349) (lf 1130531059885998102) (lf 1925349) (lf 1925349))) (node (node (lf 13758603405) (lf 3260711) (lf 9076861016248450646038) (lf 13758603405)) (node (lf 3557187603) (lf 1080962874132160564) (lf 3557187603) (lf 3557187603)) (node (lf 14966907023) (lf 8265105209906579554348) (lf 14966907023) (lf 14966907023)) (node (lf 15638241481) (lf 1130534361507938372) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230220957885309074) (lf 3490125) (lf 1062940778772758566) (lf 7822230220957885309074)) (node (lf 4362543159) (lf 1144030862041055299) (lf 4362543159) (lf 4362543159)) (node (lf 103366625961301253300994070) (lf 8265060178308352278580) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140203773452463) (lf 6125057697579801018376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990878240020267148) (lf 3162487) (lf 9002983993249698086980) (lf 990878240020267148)) (node (lf 8657575993) (lf 7822284261949826400280) (lf 8657575993) (lf 8657575993)) (node (lf 1826971) (lf 8855446071655795523656) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 7305649320498383061004) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4764917767) (lf 3260675) (lf 9445615752638705991700) (lf 4764917767)) (node (lf 59926403964941) (lf 1008913529384468508) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 9371900838335818137628) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852597349) (lf 1071946881670430756) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745222795) (lf 3277107) (lf 1044925280483213348) (lf 11745222795)) (node (lf 64324987412501) (lf 900825483422752832) (lf 64324987412501) (lf 64324987412501)) (node (lf 1513271053890756680) (lf 7822239238048180518958) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722712141) (lf 138004547862608) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 118209782161559) (lf 3178841) (lf 8707836071577133973542) (lf 118209782161559)) (node (lf 1564851) (lf 6346382606463792283672) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 7896071254737473241142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577380161132323209296) (lf 9002758780282980319240) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1297089473536032792) (lf 3359103) (lf 9445705852119044259910) (lf 1297089473536032792)) (node (lf 55531042086981) (lf 8265096191712208519192) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241755165) (lf 8855446079352376918102) (lf 6241755165) (lf 6241755165)) (node (lf 17249001705) (lf 9445615748240659480588) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1138821) (lf 1711438234930348092) (lf 8781388847497343172622) (lf 1138821)) (node (lf 1026919682631049378) (lf 900809545872900120) (lf 9445795934007196483672) (lf 1026919682631049378)) (node (lf 12027664485213765386246) (lf 6641611578635998052380) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17114587351) (lf 1130534357481406472) (lf 17114587351) (lf 17114587351))) (node (node (lf 110511187370117) (lf 3244303) (lf 9002749780780306956310) (lf 110511187370117)) (node (lf 61026049810447) (lf 1008900880973791267) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921869) (lf 7822230229749414133804) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892455) (lf 1098969578946330662) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 3375425) (lf 9002902910864219226148) (lf 29139004497941)) (node (lf 31339772796967) (lf 1144019866924638272) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 9371864819434403758126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1067481769849749676) (lf 1130538762238869612) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3825410069) (lf 3260771) (lf 118753162035256) (lf 3825410069)) (node (lf 499741) (lf 9371720692151699734552) (lf 499741) (lf 499741)) (node (lf 15101272279) (lf 7896107289032050409536) (lf 15101272279) (lf 15101272279)) (node (lf 16577880243) (lf 8560181037701221892104) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 9445881521099733975230) (lf 6051207677487115059220) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1144003925751349272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 9371756723147742019612) (lf 48933703852103) (lf 48933703852103)) (node (lf 140752589668568) (lf 1153059502712422412) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 9887797112474035109892) (lf 3408159) (lf 9445615753738217619478) (lf 9887797112474035109892)) (node (lf 12953444525) (lf 819754092724666420) (lf 12953444525) (lf 12953444525)) (node (lf 130306960629957) (lf 7527172396562072010796) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911015) (lf 138005084799032) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657349) (lf 3342663) (lf 9076843009546522525732) (lf 86321931657349)) (node (lf 135801968418983) (lf 1008918473160097859) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 7527136372163099492404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194347) (lf 7969660047360073564168) (lf 16175194347) (lf 16175194347))) (node (node (lf 118757524684948) (lf 3342703) (lf 1153055653616320568) (lf 118757524684948)) (node (lf 516143) (lf 8264952076524132401176) (lf 516143) (lf 516143)) (node (lf 778323) (lf 8855446067257749012544) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 9003074032256896827400) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 141304358904001) (lf 8560036929110215540756) (lf 11074183301)) (node (lf 3154485291) (lf 900827138327379996) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485877828) (lf 7896107269240841109532) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 137999715598372) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3424553) (lf 7305658340891777351716) (lf 112711552835717)) (node (lf 92487031301390908245950482) (lf 900819991971561526) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130855441318030) (lf 9371954890327439704108) (lf 130855441318030) (lf 130855441318030)) (node (lf 7449976939) (lf 1130522267014070342) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3260753) (lf 1153012772662345766) (lf 1237015)) (node (lf 4362543129) (lf 1144031961552699459) (lf 4362543129) (lf 4362543129)) (node (lf 135804250415303) (lf 8265096207105371308084) (lf 135804250415303) (lf 135804250415303)) (node (lf 1974385) (lf 7969732104954111623176) (lf 1974385) (lf 1974385))) (node (node (lf 188431) (lf 3309943) (lf 8781713136357328388164) (lf 188431)) (node (lf 140750441922748) (lf 9371810764144247308312) (lf 140750441922748) (lf 140750441922748)) (node (lf 2056395) (lf 8855392030659290234956) (lf 2056395) (lf 2056395)) (node (lf 17114783959) (lf 8707601870102859120652) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 1044916484390387732) (lf 11208302727)) (node (lf 11068532857727317475340) (lf 1080971123422527516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560262138234951729288) (lf 8855446047466539712540) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 1153059504323035172) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171593) (lf 3391797) (lf 1107975676205924388) (lf 1171593)) (node (lf 64324987297813) (lf 918839882200670272) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718215763) (lf 7527136368864564609070) (lf 7718215763) (lf 7718215763)) (node (lf 7584194637) (lf 1130531064315183192) (lf 7584194637) (lf 7584194637))) (node (node (lf 963853893275631750) (lf 3293529) (lf 9076843010646034153510) (lf 963853893275631750)) (node (lf 1466539) (lf 7084252369413516525592) (lf 1466539) (lf 1466539)) (node (lf 48934106603545) (lf 7527172402059630149686) (lf 48934106603545) (lf 48934106603545)) (node (lf 16175194349) (lf 74772159856648) (lf 16175194349) (lf 16175194349))) (node (node (lf 417827) (lf 3473791) (lf 9445795924111591833670) (lf 417827)) (node (lf 97926681079912863791333380) (lf 8855401009271242670104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304989) (lf 1130480481410842632) (lf 15101304989) (lf 15101304989)) (node (lf 17248985305) (lf 8707836057283482812428) (lf 17248985305) (lf 17248985305)))))) (node (node (node (node (node (lf 90117) (lf 140753999134936) (lf 6051198666989325418510) (lf 90117)) (node (lf 1351717) (lf 878287699444989976) (lf 1098997064119550032) (lf 1351717)) (node (lf 112713432342661) (lf 6420241642551826022428) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911))) (node (node (lf 11208417415) (lf 3514795) (lf 9003074038853966594068) (lf 11208417415)) (node (lf 11611234445) (lf 819749694678155308) (lf 11611234445) (lf 11611234445)) (node (lf 5167996939) (lf 7084333445201925619756) (lf 5167996939) (lf 5167996939)) (node (lf 15906709733) (lf 1130512369261789222) (lf 15906709733) (lf 15906709733))) (node (node (lf 10109185075051545919507) (lf 3408183) (lf 8560172045895129923620) (lf 10109185075051545919507)) (node (lf 93091568025198314593222676) (lf 963875884313002048) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 9371810776238875213870) (lf 14430134419) (lf 14430134419)) (node (lf 110016382146554406048989228) (lf 1153059507812696152) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677910037) (lf 3490139) (lf 9445831935316424818726) (lf 1677910037)) (node (lf 9224227824150015983770) (lf 8264843990133075312664) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287332377) (lf 8265060179407863906358) (lf 53332287332377) (lf 53332287332377)) (node (lf 16175177961) (lf 1098953083654176776) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1204359) (lf 14093889002893308969022) (lf 747675608838094862) (lf 1204359)) (node (lf 3691372583) (lf 954846689523949592) (lf 9445804950002544263272) (lf 3691372583)) (node (lf 15503794375) (lf 7895990175650529263644) (lf 15503794375) (lf 15503794375)) (node (lf 70925010280529) (lf 1130484879725854732) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 5033271307) (lf 3326229) (lf 8707610882799672016918) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 1080958476085649452) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 7379517379178834346028) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986864231) (lf 107762541953080) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801187861) (lf 3178821) (lf 1071946878650286116) (lf 46732801187861)) (node (lf 65424767508503) (lf 963880277192015939) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 8265105211006091182126) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826572574823) (lf 6051171642093026263048) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3825410057) (lf 3211625) (lf 1062968266563715128) (lf 3825410057)) (node (lf 12685058205) (lf 7822203197156533583896) (lf 12685058205) (lf 12685058205)) (node (lf 15101272277) (lf 7896125303430559924288) (lf 15101272277) (lf 15101272277)) (node (lf 7852564565) (lf 1044909887320621064) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630618117) (lf 8658083937) (lf 6125057704176870785044) (lf 4630618117)) (node (lf 7046897703) (lf 783715955829489692) (lf 7046897703) (lf 7046897703)) (node (lf 57729259986953) (lf 8855256896282189807644) (lf 57729259986953) (lf 57729259986953)) (node (lf 942183) (lf 1062934733740933134) (lf 942183) (lf 942183))) (node (node (lf 95118293049483) (lf 3244321) (lf 1153003976569520150) (lf 95118293049483)) (node (lf 1581229) (lf 954862082686738484) (lf 1581229) (lf 1581229)) (node (lf 990904631520952460) (lf 7896125292435443646508) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584161865) (lf 1130512371275055172) (lf 7584161865) (lf 7584161865))) (node (node (lf 117110136316053) (lf 3244363) (lf 9445804912619148918820) (lf 117110136316053)) (node (lf 1107989974220161190) (lf 1144026463994478659) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232775720983) (lf 9371810779537410097204) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114734831) (lf 675614714654539784) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269907) (lf 3539315) (lf 9445624786226239815748) (lf 1269907)) (node (lf 17114341567) (lf 7527091320773662916632) (lf 17114341567) (lf 17114341567)) (node (lf 1810643) (lf 8855355999663247949896) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 6051171644292049518604) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1006706695) (lf 141303419248833) (lf 1062930883168108564) (lf 1006706695)) (node (lf 11611234443) (lf 954848888547205148) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 7896125283639350624284) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 137999715794980) (lf 1925315) (lf 1925315))) (node (node (lf 3154239495) (lf 3457325) (lf 8781397866791225835556) (lf 3154239495)) (node (lf 16308953267) (lf 1008906383028650038) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 7822230230848925761582) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726091) (lf 1130537660177088582) (lf 15906726091) (lf 15906726091))) (node (node (lf 5838659591) (lf 3424597) (lf 9445615762534310641702) (lf 5838659591)) (node (lf 417835) (lf 1144037459110920227) (lf 417835) (lf 417835)) (node (lf 122609976533143) (lf 9371909858729212428340) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856913489) (lf 9445471630853560107016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 532505) (lf 3375485) (lf 9445831951809099235396) (lf 532505)) (node (lf 1614019) (lf 8855337958876459368472) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 9371954907919625748556) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 8707610877302113878028) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 155655) (lf 2089211) (lf 738668407972724750) (lf 155655)) (node (lf 29140078338053) (lf 810737553325326360) (lf 1099008059235991632) (lf 29140078338053)) (node (lf 8412670172896167502018) (lf 7379472334386467536924) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604055) (lf 1130512367248523272) (lf 8523604055) (lf 8523604055))) (node (node (lf 4899151881) (lf 3326217) (lf 738672806019235862) (lf 4899151881)) (node (lf 11611185293) (lf 878307491996762156) (lf 11611185293) (lf 11611185293)) (node (lf 13758980235) (lf 7895990184446622285868) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 1130522264866586662) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 3359035) (lf 9076680879959936892964) (lf 12013723795)) (node (lf 846776247694688404) (lf 1008911880586788928) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 46734814781461) (lf 8265042160611307880494) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057823949) (lf 1130537662458789992) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1677910025) (lf 3408225) (lf 1062957271447273528) (lf 1677910025)) (node (lf 4362575901) (lf 6641602569237720039448) (lf 4362575901) (lf 4362575901)) (node (lf 12691760790363645214744) (lf 8265105215404137693238) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1990771) (lf 7969876220142187741192) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335435) (lf 141304358953199) (lf 882783597659455502) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1008889885857701912) (lf 9445840980998586548332) (lf 88859811120685952352403462)) (node (lf 15503777927) (lf 7084360458003596869660) (lf 15503777927) (lf 15503777927)) (node (lf 106390194929471084095537232) (lf 137998105182220) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1155085) (lf 3375389) (lf 1062931982679736342) (lf 1155085)) (node (lf 12819226791) (lf 864786790463569966) (lf 12819226791) (lf 12819226791)) (node (lf 100344237589254090412032012) (lf 7379562415175108132908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798631) (lf 16844980280) (lf 7986798631) (lf 7986798631))) (node (node (lf 83418980840614172431630340) (lf 3293509) (lf 8560262117887677497380) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 1008916280780783688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 9371954891426951331886) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438291503) (lf 5534689829625983565832) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84628054252196339615170568) (lf 3195245) (lf 1153049056546455608) (lf 84628054252196339615170568)) (node (lf 4362592311) (lf 9371729699350954491928) (lf 4362592311) (lf 4362592311)) (node (lf 14564368537) (lf 7896161332227578953792) (lf 14564368537) (lf 14564368537)) (node (lf 16443662549) (lf 8707836055084459556872) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 9463472261) (lf 8657969249) (lf 738671708118220820) (lf 9463472261)) (node (lf 7046733833) (lf 819744752848519196) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745221) (lf 7822284264148849655836) (lf 57730333745221) (lf 57730333745221)) (node (lf 942147) (lf 1130531059751780372) (lf 942147) (lf 942147))) (node (node (lf 11610988677) (lf 3309861) (lf 9003056025554968707094) (lf 11610988677)) (node (lf 131954281660588) (lf 1008905279020490804) (lf 131954281660588) (lf 131954281660588)) (node (lf 1062970472097415308) (lf 8265096202707324796972) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15638257865) (lf 1130531062973005892) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283269) (lf 3391821) (lf 91264834273318) (lf 117110136283269)) (node (lf 35737953558581) (lf 1008922877850550356) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003799) (lf 8855337974269622157364) (lf 65426781003799) (lf 65426781003799)) (node (lf 140203773485231) (lf 8781325793804024987656) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478164998020038557708) (lf 3277173) (lf 1153029265336959044) (lf 10478164998020038557708)) (node (lf 1144019871287656622) (lf 9371765728147973521432) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1827027) (lf 9371900862525073948744) (lf 1827027) (lf 1827027)) (node (lf 13798732086116386258998) (lf 6125057699778824273932) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1543626759) (lf 3195139) (lf 882786896194338836) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 1008892084880695324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 7896161312436369653788) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 1130531060825522212) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222791) (lf 3440943) (lf 891802890870915108) (lf 11745222791)) (node (lf 31339638579221) (lf 1144014369366499382) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513262256791060552) (lf 9371756733043346669614) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9224444023324234301610) (lf 127553751547984) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118207768879251) (lf 3424599) (lf 1071947978161913894) (lf 118207768879251)) (node (lf 1548459) (lf 1144046257687216240) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571222) (lf 7379562420672666271798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13577380161132323242088) (lf 7969741112153366380552) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6509797401) (lf 3473789) (lf 1153030364848586822) (lf 6509797401)) (node (lf 1613893) (lf 8265060162915189489688) (lf 1613893) (lf 1613893)) (node (lf 761941) (lf 8855446078252865290324) (lf 761941) (lf 761941)) (node (lf 17249001717) (lf 882782498147827724) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 548883) (lf 8657936477) (lf 7969732108252646506510) (lf 548883)) (node (lf 125906229502117) (lf 864780748853870616) (lf 1153055653616320592) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 8264916049926136627228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843423) (lf 1130531058946473992) (lf 1843423) (lf 1843423))) (node (node (lf 110511187370119) (lf 3260685) (lf 7969732112650693017622) (lf 110511187370119)) (node (lf 130303739076749) (lf 918841537910636588) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 7084360466799689891884) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 1130533259983028262) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004465171) (lf 3506491) (lf 8560181053094384680996) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 1080969471201927232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 7896125293534955274286) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080994218402152620) (lf 1099008061853302892) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 48929945346057) (lf 3162467) (lf 1062958370958917688) (lf 48929945346057)) (node (lf 499765) (lf 7895981166252251250712) (lf 499765) (lf 499765)) (node (lf 119311441764553) (lf 9372026953419035902006) (lf 119311441764553) (lf 119311441764553)) (node (lf 13651122103080490516530) (lf 9445615746041636225032) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 7158066364012550996100) (lf 140204310257855) (lf 9003056021156922195982) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 1080947480969371672) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964805) (lf 7896017197248293535772) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709958095064) (lf 1062934733606715404) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 42334217674757) (lf 3490077) (lf 882787995705966614) (lf 42334217674757)) (node (lf 16040452239) (lf 1008913530592428078) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114897932) (lf 8265006130714777223212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257863) (lf 129752774836280) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626131) (lf 3227975) (lf 9445705833427346587684) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 954875276826345539) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 8264961099116549947444) (lf 134704470204565) (lf 134704470204565)) (node (lf 13503584177088541540398) (lf 7231790284410349322248) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 119307280490633) (lf 3260783) (lf 1153051255569743928) (lf 119307280490633)) (node (lf 4228309039) (lf 7527082313574408159256) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 8265105220901695832128) (lf 14564270233) (lf 14564270233)) (node (lf 16443416757) (lf 9003056017858387312648) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10000375941) (lf 17249067233) (lf 747678905762365460) (lf 10000375941)) (node (lf 1333122666856742920) (lf 878307490923020316) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 48933703852041) (lf 9371810766343270563868) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990885) (lf 747687708499165220) (lf 1990885) (lf 1990885))) (node (node (lf 13758734477) (lf 3309863) (lf 9445795897723312766998) (lf 13758734477)) (node (lf 7717953587) (lf 1144013269854871604) (lf 7717953587) (lf 7717953587)) (node (lf 16040648847) (lf 8855401020266358947884) (lf 16040648847) (lf 16040648847)) (node (lf 16175145161) (lf 1130537660042870852) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822230218758660702340) (lf 3178833) (lf 1071947978161717286) (lf 7822230218758660702340)) (node (lf 3825655833) (lf 1008923970718318659) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 8855355988668131672116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040911023) (lf 738665109437841416) (lf 16040911023) (lf 16040911023))) (node (node (lf 990895282651873428) (lf 3211639) (lf 9076770969544670511172) (lf 990895282651873428)) (node (lf 11806492703664705601592) (lf 7896071238244798824472) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1728715) (lf 9371954905720602493000) (lf 1728715) (lf 1728715)) (node (lf 16577880279) (lf 738667310071709708) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 891794095449096212) (lf 4765048839)) (node (lf 59926403915789) (lf 1080949679992365084) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258756) (lf 8265105201110486532124) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047258181) (lf 1130537657895387172) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222791) (lf 3309875) (lf 1062939679261130788) (lf 11745222791)) (node (lf 31339638464533) (lf 900827140743299136) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078755400) (lf 8264961095818015064110) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7315742797) (lf 138004682096720) (lf 7315742797) (lf 7315742797))) (node (node (lf 118209782145171) (lf 3211609) (lf 9002983976757023670310) (lf 118209782145171)) (node (lf 1564843) (lf 6420169582758764707864) (lf 1564843) (lf 1564843)) (node (lf 1777753) (lf 8265006136212335362102) (lf 1777753) (lf 1777753)) (node (lf 13577380161132188991568) (lf 9445480638052814864392) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 303139) (lf 3383707) (lf 9445777909713082318918) (lf 303139)) (node (lf 46734412128261) (lf 8855392002071987912728) (lf 46734412128261) (lf 46734412128261)) (node (lf 761885) (lf 9371954913417183887446) (lf 761885) (lf 761885)) (node (lf 17249001689) (lf 7969885229540465754124) (lf 17249001689) (lf 17249001689))))) (node (node (node (node (lf 1204357) (lf 1711438234393477180) (lf 9002749776382260445198) (lf 1204357)) (node (lf 1026915284114751620) (lf 918823944382414872) (lf 9445804941206451241048) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 7084333436405832597532) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2089183) (lf 1130537656016338952) (lf 2089183) (lf 2089183))) (node (node (lf 13490135177) (lf 3326223) (lf 9076536757075279380502) (lf 13490135177)) (node (lf 61026049777679) (lf 1008900885470511148) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 8264952087519248678956) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449944167) (lf 1130537658029604902) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190542357) (lf 3408193) (lf 9445624768634053771300) (lf 46731190542357)) (node (lf 31339772796951) (lf 1144021520621748288) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726246480931749908) (lf 7896161322331974303790) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080994217999302828) (lf 1153059509154873452) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5972893717) (lf 3309923) (lf 129749620490296) (lf 5972893717)) (node (lf 12953559221) (lf 6641611576436974796824) (lf 12953559221) (lf 12953559221)) (node (lf 123709622509721) (lf 8265042170506912530496) (lf 123709622509721) (lf 123709622509721)) (node (lf 9224480056519836713138) (lf 8707754990291166740488) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483101701) (lf 9445881521099197104318) (lf 675621311724306452) (lf 2483101701)) (node (lf 3825524773) (lf 1143997876692082712) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874311) (lf 7084369465202851627036) (lf 57729796874311) (lf 57729796874311)) (node (lf 140752589652184) (lf 1130494775464869902) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9887797121270128132100) (lf 3440927) (lf 7969885235038023893014) (lf 9887797121270128132100)) (node (lf 1433773) (lf 864790095440904244) (lf 1433773) (lf 1433773)) (node (lf 121509793800333) (lf 8265042159511796252716) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781959) (lf 138005219033144) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339658901) (lf 3375433) (lf 9445777891021384646692) (lf 99516339658901)) (node (lf 105015642742935) (lf 1008918479804039244) (lf 105015642742935) (lf 105015642742935)) (node (lf 9002984002601856041108) (lf 7822284277342989189172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192090799) (lf 8559955857719852957704) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 972861642219094152) (lf 3375473) (lf 891820483728162884) (lf 972861642219094152)) (node (lf 8523341871) (lf 8855247886883911794712) (lf 8523341871) (lf 8523341871)) (node (lf 778315) (lf 9371954901322555981888) (lf 778315) (lf 778315)) (node (lf 69826975260759) (lf 9076861008551869251592) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13221666949) (lf 141304358772929) (lf 8707610881700160389140) (lf 13221666949)) (node (lf 3020251147) (lf 918823944650850332) (lf 3020251147) (lf 3020251147)) (node (lf 99135164195684672269221896) (lf 8265042150715703230492) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 1130511269615927332) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3457321) (lf 747687703466000420) (lf 112711552966797)) (node (lf 12282405043) (lf 900819985864613942) (lf 12282405043) (lf 12282405043)) (node (lf 130856783528078) (lf 9372026947921477763116) (lf 130856783528078) (lf 130856783528078)) (node (lf 7315742795) (lf 1044943975603830854) (lf 7315742795) (lf 7315742795))) (node (node (lf 3691192343) (lf 3293521) (lf 882796791798988838) (lf 3691192343)) (node (lf 499763) (lf 1080987063388209187) (lf 499763) (lf 499763)) (node (lf 119311441649815) (lf 8855392017465150701620) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856946281) (lf 8560027915313891016712) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1288081174635397134) (lf 3342711) (lf 9076861041537218084932) (lf 1288081174635397134)) (node (lf 565315) (lf 7527172385566955733016) (lf 565315) (lf 565315)) (node (lf 1663131) (lf 9371900864724097204300) (lf 1663131) (lf 1663131)) (node (lf 17114783927) (lf 8781388846397831544844) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1062930883168305172) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 1144003926019784732) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044953874296258696) (lf 9371954881531346681884) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7852564549) (lf 91269867438118) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155209) (lf 3424565) (lf 1153011673150717988) (lf 1155209)) (node (lf 93089501971846011145191444) (lf 918841539252813888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 7822284274044454305838) (lf 14430150867) (lf 14430150867)) (node (lf 7584194605) (lf 1062968269717995608) (lf 7584194605) (lf 7584194605))) (node (node (lf 963870386017198226) (lf 3359067) (lf 9445777892120896274470) (lf 963870386017198226)) (node (lf 1466523) (lf 7379400274593406222360) (lf 1466523) (lf 1466523)) (node (lf 53332287348809) (lf 7896107283534492270646) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419363561) (lf 972852292208754696) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1351843) (lf 3506559) (lf 9003083073541012045894) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 9371909843336049639448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 1130481580922486792) (lf 14832804045) (lf 14832804045)) (node (lf 16443580633) (lf 9445705820233207054348) (lf 16443580633) (lf 16443580633)))))) (node (node (node (node (node (lf 155653) (lf 135256306680024) (lf 6051207674188580175886) (lf 155653)) (node (lf 3557138469) (lf 774708756306296856) (lf 1153040260453302352) (lf 3557138469)) (node (lf 125908377247941) (lf 6641602571436743295004) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338135) (lf 85221278416904) (lf 6510338135) (lf 6510338135))) (node (node (lf 13355901063) (lf 3547567) (lf 9076861015148939018260) (lf 13355901063)) (node (lf 15906218155) (lf 864785690750451747) (lf 15906218155) (lf 15906218155)) (node (lf 12175328511995280900106) (lf 7379481350381815316524) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16443580645) (lf 91269867634726) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 3424567) (lf 8707745998485074772004) (lf 10134659219)) (node (lf 99517816152213) (lf 963875879145463872) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 7527172397661583638574) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057873101) (lf 1062977065811017832) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13745439023113) (lf 3539291) (lf 891820483057057848) (lf 13745439023113)) (node (lf 1548349) (lf 8855139800492854706200) (lf 1548349) (lf 1548349)) (node (lf 48933972287513) (lf 8855355989767643299894) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248952557) (lf 1152996279987929096) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 1335431) (lf 14093889002893308837950) (lf 1044913185855307790) (lf 1335431)) (node (lf 6912598055) (lf 954870333587488792) (lf 9003083094431732973676) (lf 6912598055)) (node (lf 13490512007) (lf 8264925057125391384604) (lf 13490512007) (lf 13490512007)) (node (lf 6510288977) (lf 1130494775330652172) (lf 6510288977) (lf 6510288977))) (node (node (lf 9597722763) (lf 3277079) (lf 891795194289520662) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 1080971124496269356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162573) (lf 7527091331768779194412) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927751) (lf 138001863180344) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801122309) (lf 3195205) (lf 1098968476817162276) (lf 46732801122309)) (node (lf 65424633258023) (lf 1008916274136809507) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319253) (lf 8855401021365870575662) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129856897071) (lf 639585917635510280) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5972893705) (lf 3228009) (lf 1098997064119550008) (lf 5972893705)) (node (lf 12684992669) (lf 7895990173451506008088) (lf 12684992669) (lf 12684992669)) (node (lf 123709622493337) (lf 8265060184905422045248) (lf 123709622493337) (lf 123709622493337)) (node (lf 7852564533) (lf 1062924286098538504) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2483200005) (lf 8658083905) (lf 738671706507608084) (lf 2483200005)) (node (lf 7046750217) (lf 783712101566103580) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852101) (lf 9371765730346996776988) (lf 48933703852101) (lf 48933703852101)) (node (lf 843811) (lf 1130533258372415502) (lf 843811) (lf 843811))) (node (node (lf 112710479093899) (lf 3277089) (lf 8707836062781040951318) (lf 112710479093899)) (node (lf 16174817453) (lf 963869282075697204) (lf 16174817453) (lf 16174817453)) (node (lf 1062962225558880396) (lf 8265060173910305767468) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13282160193960349040712) (lf 138001863278660) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516339626117) (lf 3293515) (lf 9445831934216913190948) (lf 99516339626117)) (node (lf 1107989974220161174) (lf 1144026468625399884) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 65426915254343) (lf 7527172400960118521908) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735727) (lf 675614716265152520) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269899) (lf 3178869) (lf 972885277557784644) (lf 1269899)) (node (lf 12819292335) (lf 7896026202248525037592) (lf 12819292335) (lf 12819292335)) (node (lf 1810635) (lf 9371864833728054919240) (lf 1810635) (lf 1810635)) (node (lf 65427854778423) (lf 6051198665889813790732) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1543577607) (lf 1157564758318907584) (lf 1098959680723943444) (lf 1543577607)) (node (lf 15772000427) (lf 954870333855924252) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 8265060165114212745244) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925283) (lf 972867689868099620) (lf 1925283) (lf 1925283))) (node (node (lf 1215997189164187654) (lf 3506477) (lf 9002758795676143108132) (lf 1215997189164187654)) (node (lf 8929043885775664726162) (lf 1008906378532118582) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 7896017207143898185774) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726059) (lf 1130538759688732742) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838921751) (lf 3539285) (lf 9002902911963730853926) (lf 5838921751)) (node (lf 1414164371881738282) (lf 1144037461594194016) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 135804116066455) (lf 8855446060660679245876) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926084202577) (lf 747672308692598792) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 794649) (lf 3391869) (lf 972886377069412422) (lf 794649)) (node (lf 1630403) (lf 9371846792941266337816) (lf 1630403) (lf 1630403)) (node (lf 794717) (lf 9372026965513663807564) (lf 794717) (lf 794717)) (node (lf 140204310323383) (lf 9445480640251838119948) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 548871) (lf 2056435) (lf 7231862345302922264590) (lf 548871)) (node (lf 55528894341157) (lf 810731500307120152) (lf 1108015258624950352) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 7527046286976412385308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778327) (lf 137997836746760) (lf 778327) (lf 778327))) (node (node (lf 9740205143286557491204) (lf 3178765) (lf 7231862349700968775702) (lf 9740205143286557491204)) (node (lf 15906218149) (lf 900814488306475052) (lf 15906218149) (lf 15906218149)) (node (lf 1925323) (lf 8264925065921484406828) (lf 1925323) (lf 1925323)) (node (lf 15906676933) (lf 1044926383417786406) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161207443) (lf 3391803) (lf 9445615761434799013924) (lf 14161207443)) (node (lf 1098981675319574692) (lf 1008911876090257472) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327403610181) (lf 8855337970971087274030) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057823917) (lf 1130538761970434152) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3825410071) (lf 3473761) (lf 1098986069003108408) (lf 3825410071)) (node (lf 532541) (lf 7084324427007554584600) (lf 532541) (lf 532541)) (node (lf 12691792317210438467608) (lf 8855401025763917086774) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986913395) (lf 8560172030501967134728) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597579) (lf 141304358953151) (lf 9445615749340171108366) (lf 1597579)) (node (lf 100617059360903) (lf 1008913529116033048) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 7379508363183486566428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345490649) (lf 972862741059141644) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 24740957888523) (lf 3391773) (lf 1071939182068695062) (lf 24740957888523)) (node (lf 11745419407) (lf 1008901980485435427) (lf 11745419407) (lf 11745419407)) (node (lf 100344827885064449117683724) (lf 7527136367765052981292) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6912794663) (lf 138003205521464) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657363) (lf 3342661) (lf 8707836070477622345764) (lf 86321931657363)) (node (lf 93696104730989123407855654) (lf 1080973874818842696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 9372026949020989390894) (lf 134705007206597) (lf 134705007206597)) (node (lf 13503584177088541573222) (lf 6051198663690790535176) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 84122774184073) (lf 3244397) (lf 1071986461069115448) (lf 84122774184073)) (node (lf 4362592303) (lf 6715425574329711493144) (lf 4362592303) (lf 4362592303)) (node (lf 15101272265) (lf 8265096213702441074752) (lf 15101272265) (lf 15101272265)) (node (lf 16443662517) (lf 9002983960264349253640) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10000343173) (lf 8657969217) (lf 7969732111551181389844) (lf 10000343173)) (node (lf 7046897673) (lf 819740898585133084) (lf 7046897673) (lf 7046897673)) (node (lf 48933166948361) (lf 7896071240443822080028) (lf 48933166948361) (lf 48933166948361)) (node (lf 106994141370981130044981282) (lf 1062934734143586324) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13758472325) (lf 3326245) (lf 9445777883324803252246) (lf 13758472325)) (node (lf 1466419) (lf 1008913530995081268) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 8855392013067104190508) (lf 13624729743) (lf 13624729743)) (node (lf 16175145189) (lf 1062957274601717828) (lf 16175145189) (lf 16175145189))) (node (node (lf 6641530511650192507012) (lf 3440973) (lf 972868784883171366) (lf 6641530511650192507012)) (node (lf 3825655861) (lf 1080980469741125716) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 9371846808334429126708) (lf 65426780905495) (lf 65426780905495)) (node (lf 16040943791) (lf 9002686722688942260232) (lf 16040943791) (lf 16040943791))) (node (node (lf 121506572181645) (lf 3309941) (lf 8560262135479863541828) (lf 121506572181645)) (node (lf 1581121) (lf 7379562404179991855128) (lf 1581121) (lf 1581121)) (node (lf 1827019) (lf 8265105225299742343240) (lf 1827019) (lf 1827019)) (node (lf 13798700558169410289718) (lf 738667308461096972) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 8560172037099036901396) (lf 2617368583)) (node (lf 1417261) (lf 1008895937198424092) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 8265096193911231774748) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 1062939682415673380) (lf 1876069) (lf 1876069))) (node (node (lf 1171591) (lf 3457327) (lf 90165322645540) (lf 1171591)) (node (lf 64325255864371) (lf 900825483422728227) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513271052884082760) (lf 7084369475098456277038) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1941613) (lf 138004279394384) (lf 1941613) (lf 1941613))) (node (node (lf 100615582834823) (lf 3473751) (lf 1153012772662542374) (lf 100615582834823)) (node (lf 1548443) (lf 1144046255204073539) (lf 1548443) (lf 1548443)) (node (lf 9076770979996205891734) (lf 7527136373262611120182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13577312605488510992464) (lf 8560036922513145774088) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6510092317) (lf 3506557) (lf 8560262136579375169606) (lf 6510092317)) (node (lf 46734412161093) (lf 8855355973274968883224) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 9371954912317672259668) (lf 6241820701) (lf 6241820701)) (node (lf 16577896681) (lf 7969876222341210996748) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1711438234930479196) (lf 8560027918612425900046) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 864774695835664408) (lf 8781713147352444665944) (lf 125906229436549)) (node (lf 1630279) (lf 8855211860285916020764) (lf 1630279) (lf 1630279)) (node (lf 17114603743) (lf 1062934733338279944) (lf 17114603743) (lf 17114603743))) (node (node (lf 10268778629) (lf 3326221) (lf 8560027923010472411158) (lf 10268778629)) (node (lf 8707709974640019669132) (lf 954857684640227372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 7379508371979579588652) (lf 44535388921925) (lf 44535388921925)) (node (lf 15369543845) (lf 1071947981182058534) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190509587) (lf 3522875) (lf 8707755005684329529380) (lf 46731190509587)) (node (lf 1098981675319459988) (lf 1080971125838446656) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762974726248130400632900) (lf 8265060175009817395246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8855504637150434525356) (lf 1130537662727225452) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 48932092846103) (lf 3195235) (lf 1098987168514752568) (lf 48932092846103)) (node (lf 4094009373) (lf 8264916047727113371672) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 7527172407557188288576) (lf 14564384981) (lf 14564384981)) (node (lf 16577896691) (lf 891787498379329544) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 9445881521099734106334) (lf 9076861011850404134926) (lf 1089541)) (node (lf 1035923583015338118) (lf 1080971123154092056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 8264952078723155656732) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564942040) (lf 1130533258238197772) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217805837) (lf 3522845) (lf 7969876227838769135638) (lf 42334217805837)) (node (lf 131403384938639) (lf 1080959579020197934) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 8855301941074556616748) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257831) (lf 138004547862584) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670547) (lf 3260743) (lf 8707908128071660404772) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 963882476215304259) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 8855256909476329340980) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13503584176538450182190) (lf 7305577260705321746440) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 84122707067016) (lf 3285391) (lf 1153052355081388088) (lf 84122707067016)) (node (lf 516151) (lf 7822230218754297856024) (lf 516151) (lf 516151)) (node (lf 8265118743802991411352) (lf 8855401031261475225664) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 134705544077493) (lf 9445777875628221857800) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074117765) (lf 17249067201) (lf 7231871355800711905300) (lf 11074117765)) (node (lf 1333122668064718856) (lf 900809546141335580) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 57729796874249) (lf 7527172387765978988572) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 1130494776941264932) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3375401) (lf 747687701855387684) (lf 95118293049477)) (node (lf 3691405331) (lf 864791194952532022) (lf 3691405331) (lf 3691405331)) (node (lf 130856783528134) (lf 9371909854331165917228) (lf 130856783528134) (lf 130856783528134)) (node (lf 1080992019110461640) (lf 1153059506470518852) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7822230220957683957892) (lf 3211601) (lf 1098969576328593446) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 1008923977362178134) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 9371864822732938641460) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114718383) (lf 7231862342004387381256) (lf 17114718383) (lf 17114718383))) (node (node (lf 990895282651873420) (lf 3252619) (lf 9445705851019532632132) (lf 990895282651873420)) (node (lf 17248559295) (lf 8265006119719660945432) (lf 17248559295) (lf 17248559295)) (node (lf 2056403) (lf 9372026963314640552008) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 7969732107153134878732) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 8707754996888236507156) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 1080953531236483100) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 972888033719779464) (lf 8855401011470265925660) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047258149) (lf 1107975678689460260) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722761) (lf 3326259) (lf 1071946878650089508) (lf 9597722761)) (node (lf 64325255864357) (lf 918839882200645667) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 8855256906177794457646) (lf 1728595) (lf 1728595)) (node (lf 7315742765) (lf 138005084799056) (lf 7315742765) (lf 7315742765))) (node (node (lf 118209782145159) (lf 3227993) (lf 9445705834526858215462) (lf 118209782145159)) (node (lf 1564827) (lf 6641530511643681980440) (lf 1564827) (lf 1564827)) (node (lf 53332287348821) (lf 8855301946572114755638) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192107241) (lf 882780298319167496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 319523) (lf 3408255) (lf 9003074066341757288518) (lf 319523)) (node (lf 97926681115943860034904130) (lf 9371900836136794882072) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305045) (lf 9372026971011221946454) (lf 15101305045) (lf 15101305045)) (node (lf 16577798361) (lf 972854491232206860) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 1335429) (lf 1711431637323710524) (lf 9076536752677232869390) (lf 1335429)) (node (lf 1026919682161262724) (lf 918817891968114712) (lf 9445831962804215513176) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 7379481341585722294300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 1130538755527983112) (lf 1843297) (lf 1843297))) (node (node (lf 900803497552822404) (lf 3391763) (lf 9445471638550141501462) (lf 900803497552822404)) (node (lf 11142112669538808283150) (lf 1008900880973979692) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 42336231399437) (lf 8855247897879028072492) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986815079) (lf 1107976778201088038) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801155093) (lf 3473729) (lf 972867685371740196) (lf 46732801155093)) (node (lf 65424767508531) (lf 918844286085726280) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400518164) (lf 8265096203806836424750) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1957999) (lf 8559919828922833928200) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 3342691) (lf 134148203872312) (lf 31337759285257)) (node (lf 12953559213) (lf 7084333434206809341976) (lf 12953559213) (lf 12953559213)) (node (lf 14564384969) (lf 8855337980866691924032) (lf 14564384969) (lf 14564384969)) (node (lf 2007157) (lf 9002902895471056437256) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 9408965512754617893054) (lf 675621313334919188) (lf 4630585349)) (node (lf 2617548809) (lf 1144021517937393688) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453641) (lf 7379517370382741323804) (lf 44535120453641) (lf 44535120453641)) (node (lf 843877) (lf 85221681070094) (lf 843877) (lf 843877))) (node (node (lf 10537246859) (lf 3473695) (lf 972859988790345750) (lf 10537246859)) (node (lf 1581231) (lf 864790088998453300) (lf 1581231) (lf 1581231)) (node (lf 130305886822541) (lf 8855337969871575646252) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 140747891277880) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525703317) (lf 3408201) (lf 9003074047650059616292) (lf 117108525703317)) (node (lf 135802505322663) (lf 1080976071694614604) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 7896071253637961613364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203907735783) (lf 8707529810309797806088) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118757524684936) (lf 3408241) (lf 7969885260326791331908) (lf 118757524684936)) (node (lf 1040447) (lf 9371756720948718764056) (lf 1040447) (lf 1040447)) (node (lf 680011) (lf 9372026958916594040896) (lf 680011) (lf 680011)) (node (lf 69826975260727) (lf 9445795890026731372552) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13221798021) (lf 17248952545) (lf 9002758786880050085908) (lf 13221798021)) (node (lf 7181017131) (lf 918820090991370268) (lf 7181017131) (lf 7181017131)) (node (lf 99135754527527676485877768) (lf 8855337961075482624028) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892547) (lf 891802896575283236) (lf 1892547) (lf 1892547))) (node (node (lf 7527046286980775231620) (lf 3375405) (lf 7969741127546529169444) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 918834390481076278) (lf 12148170899) (lf 12148170899)) (node (lf 130856783495310) (lf 7084360467899201519662) (lf 130856783495310) (lf 130856783495310)) (node (lf 7449960523) (lf 1130531063107223622) (lf 7449960523) (lf 7449960523))) (node (node (lf 5838675991) (lf 3342673) (lf 7969876236634862157862) (lf 5838675991)) (node (lf 499755) (lf 1080987066810892384) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 9371900851529957670964) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926084202605) (lf 8707601867903835865096) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 237593) (lf 3449251) (lf 9445795923012080205892) (lf 237593)) (node (lf 581699) (lf 7822320290746845429784) (lf 581699) (lf 581699)) (node (lf 9224371956932425629850) (lf 8855401037858544992332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577781975) (lf 9445471633052583362572) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 8707836061681529323540) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 1144000075715338268) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874296242312) (lf 9372026939125384740892) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7852564517) (lf 137999849816102) (lf 7852564517) (lf 7852564517))) (node (node (lf 9530605704) (lf 3473717) (lf 7305793448880598712356) (lf 9530605704)) (node (lf 93091568025198314593337380) (lf 954868685058244672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 7896071250339426730030) (lf 16309199059) (lf 16309199059)) (node (lf 62129722466349) (lf 1130533263338471512) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870386017198214) (lf 3391835) (lf 9003074048749571244070) (lf 963870386017198214)) (node (lf 2056371) (lf 7526974227183351070744) (lf 2056371) (lf 2056371)) (node (lf 53332287348761) (lf 8265042165009354391606) (lf 53332287348761) (lf 53332287348761)) (node (lf 16175194345) (lf 1044909887320424456) (lf 16175194345) (lf 16175194345))) (node (node (lf 1368227) (lf 3539327) (lf 9445831952908610863174) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 8855446045267516456984) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832803997) (lf 738675560167014408) (lf 14832803997) (lf 14832803997)) (node (lf 17248887001) (lf 9445777877827245113356) (lf 17248887001) (lf 17248887001)))))) (node (node (node (node (node (lf 286725) (lf 140753999036632) (lf 675618013189423118) (lf 286725)) (node (lf 6778363941) (lf 774702703288090648) (lf 1062977062656868432) (lf 6778363941)) (node (lf 117111747289221) (lf 6715389547731715719196) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523620447) (lf 137997836550152) (lf 8523620447) (lf 8523620447))) (node (node (lf 13356032135) (lf 3178761) (lf 9445795896623801139220) (lf 13356032135)) (node (lf 130303739125901) (lf 864785697394393132) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679563) (lf 7527055302971760164908) (lf 1679563) (lf 1679563)) (node (lf 15638241477) (lf 137999850012710) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 3473719) (lf 8781532974780047196196) (lf 12013707411)) (node (lf 103915996881045) (lf 963877535526600768) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 7822320302841473335342) (lf 1744981) (lf 1744981)) (node (lf 132507057873069) (lf 1130533264412213352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759301653) (lf 3318163) (lf 972885277557686328) (lf 31337759301653)) (node (lf 4362575925) (lf 9371648634557661675544) (lf 4362575925) (lf 4362575925)) (node (lf 53332287234073) (lf 8265096208204882935862) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248952553) (lf 7305793433487435923464) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1597575) (lf 14093889002892771967038) (lf 1062927584633225230) (lf 1597575)) (node (lf 30239724199943) (lf 963853888912908312) (lf 9076870070726705397868) (lf 30239724199943)) (node (lf 15503909063) (lf 8855220867485170778140) (lf 15503909063) (lf 15503909063)) (node (lf 8657838169) (lf 1130511268005314572) (lf 8657838169) (lf 8657838169))) (node (node (lf 11476770955) (lf 3326231) (lf 82468741251094) (lf 11476770955)) (node (lf 11745452199) (lf 1144008871808360492) (lf 11745452199) (lf 11745452199)) (node (lf 59928551661581) (lf 8264961094718503436332) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 108862053597240) (lf 7449927719) (lf 7449927719))) (node (node (lf 83417800140907063963435012) (lf 3227973) (lf 1107975676206120996) (lf 83417800140907063963435012)) (node (lf 65424633258007) (lf 1008916278633300040) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771141) (lf 9371909855430677545006) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826572574767) (lf 8559928836122088685576) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5973155865) (lf 3309929) (lf 1153040260453302328) (lf 5973155865)) (node (lf 864795044384964764) (lf 8264925054926368129048) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14564368585) (lf 8855355995265201438784) (lf 14564368585) (lf 14564368585)) (node (lf 7852433461) (lf 1152996279988125704) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630683653) (lf 70927023743073) (lf 7231862348601457147924) (lf 4630683653)) (node (lf 3825508361) (lf 810737553593761820) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874309) (lf 7379562406379015110684) (lf 57729796874309) (lf 57729796874309)) (node (lf 942187) (lf 1130493676355878932) (lf 942187) (lf 942187))) (node (node (lf 112711552835723) (lf 3293473) (lf 9445705825730765193238) (lf 112711552835723)) (node (lf 1974445) (lf 1008905279020367907) (lf 1974445) (lf 1974445)) (node (lf 1062970472097464460) (lf 8855355984270085161004) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175145191) (lf 1130522266879852612) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525670533) (lf 3342667) (lf 882796790993584166) (lf 117108525670533)) (node (lf 1107986125593821334) (lf 963886874261880899) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106488855) (lf 7822320306140008218676) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194287) (lf 7969669054559328321544) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286173) (lf 3195253) (lf 1044942872669454404) (lf 1286173)) (node (lf 17114325175) (lf 8264961083723387158552) (lf 17114325175) (lf 17114325175)) (node (lf 2056413) (lf 8265096218100487585864) (lf 2056413) (lf 2056413)) (node (lf 13798732086116386390102) (lf 6051207673089068548108) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 1153002877057695764) (lf 2617319431)) (node (lf 11745452171) (lf 963859940924637212) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 8855355975473992138780) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990851) (lf 1130522264732368932) (lf 1990851) (lf 1990851))) (node (node (lf 11745222795) (lf 3359023) (lf 9445480653445977653284) (lf 11745222795)) (node (lf 1482805) (lf 1008913531129298998) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 8264952088618760306734) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943819) (lf 1153059506604736582) (lf 16040943819) (lf 16040943819))) (node (node (lf 84023517546404981246148614) (lf 3359063) (lf 1044926379995037734) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 1144037459110920259) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571270) (lf 9371954894725486215220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129722695761) (lf 7231871349203642138632) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 794689) (lf 3416479) (lf 1044943972181082182) (lf 794689)) (node (lf 1663171) (lf 7822338305145354944536) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 8265105231896812109908) (lf 6510321693) (lf 6510321693)) (node (lf 140204310192311) (lf 1062926485121597452) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 155659) (lf 2056427) (lf 7305649321597894688782) (lf 155659)) (node (lf 88255274414894044026257412) (lf 819738699561877528) (lf 1153051255569743952) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 7822194192156302082076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1040479) (lf 1130522262853320712) (lf 1040479) (lf 1040479))) (node (node (lf 10268778631) (lf 3195149) (lf 7305649325995941199894) (lf 10268778631)) (node (lf 15906349229) (lf 918828892922937388) (lf 15906349229) (lf 15906349229)) (node (lf 1663115) (lf 8855220876281263800364) (lf 1663115) (lf 1663115)) (node (lf 15906676901) (lf 1130531060959739942) (lf 15906676901) (lf 15906676901))) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 891802891542118436) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 1008913531800387648) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48933972254741) (lf 9371846805035894243374) (lf 48933972254741) (lf 48933972254741)) (node (lf 130307497500845) (lf 1153059508886437992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972893719) (lf 3490145) (lf 1153029265336860728) (lf 5972893719)) (node (lf 4094074925) (lf 7379472332187444281368) (lf 4094074925) (lf 4094074925)) (node (lf 12691792317210304249880) (lf 8855446061760190873654) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7852679219) (lf 8707745983091911983112) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1335443) (lf 141304358887615) (lf 1062927584633421838) (lf 1335443)) (node (lf 127005875364007) (lf 1080947480969109528) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 7527082315773431414812) (lf 1646665) (lf 1646665)) (node (lf 141302345474265) (lf 1130522263121756172) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 42334217674763) (lf 3440925) (lf 1107967979624529942) (lf 42334217674763)) (node (lf 16040452263) (lf 1008901984982138926) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947084) (lf 7822284272944942678060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 127553751547960) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190675) (lf 3162439) (lf 8781623046772594769956) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 1144024264971190339) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 7527091336166825705524) (lf 121510330671253) (lf 121510330671253)) (node (lf 110621361578709332567834670) (lf 6124985639985762959368) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 119307280507029) (lf 3162479) (lf 1099008059235991608) (lf 119307280507029)) (node (lf 532543) (lf 7084360455804573614104) (lf 532543) (lf 532543)) (node (lf 123709622395033) (lf 8855392024062220468288) (lf 123709622395033) (lf 123709622395033)) (node (lf 16443547861) (lf 9445705818034183798792) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074084997) (lf 8657838145) (lf 8560027921910960783380) (lf 11074084997)) (node (lf 1333096278577676296) (lf 864780749122306076) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 57729259970569) (lf 8265006121918684200988) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 1130537656821645332) (lf 1892581) (lf 1892581))) (node (node (lf 11611119757) (lf 3227943) (lf 8781713111068560949270) (lf 11611119757)) (node (lf 3691421747) (lf 1080962877555081268) (lf 3691421747) (lf 3691421747)) (node (lf 16040845511) (lf 9371900847131911159852) (lf 16040845511) (lf 16040845511)) (node (lf 132506789388489) (lf 1130533261996294212) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7822122132367603810436) (lf 3457357) (lf 1044926379994841126) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 1080980466318344259) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 7822338320538517733428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114718439) (lf 9445408580458776805384) (lf 17114718439) (lf 17114718439))) (node (node (lf 846763051944411276) (lf 3342709) (lf 8707836088069808390212) (lf 846763051944411276)) (node (lf 4362575929) (lf 7527136356769936703512) (lf 4362575929) (lf 4362575929)) (node (lf 2056415) (lf 8855401035659521736776) (lf 2056415) (lf 2056415)) (node (lf 13798732086115580952630) (lf 7231862344203410636812) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4764852231) (lf 3227907) (lf 8707745989688981749780) (lf 4764852231)) (node (lf 24741897609229) (lf 1008892084880957468) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 8855392004271011168284) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 1130533259848810532) (lf 7315726437) (lf 7315726437))) (node (node (lf 1433743) (lf 3506479) (lf 972867685371543588) (lf 1433743)) (node (lf 64324987412517) (lf 900825489529700416) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513271053890756684) (lf 7379517380278345973806) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7584194667) (lf 129752774836304) (lf 7584194667) (lf 7584194667))) (node (node (lf 118207768879239) (lf 3490135) (lf 8560262118987189125158) (lf 118207768879239)) (node (lf 2056381) (lf 1144046259834699888) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061472918) (lf 7822284278442500816950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13577380161132323242064) (lf 8707610875103090622472) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 6510092313) (lf 3539325) (lf 8707836089169320017990) (lf 6510092313)) (node (lf 55531042054213) (lf 9371864807339775852568) (lf 55531042054213) (lf 55531042054213)) (node (lf 761933) (lf 9372026969911710318676) (lf 761933) (lf 761933)) (node (lf 16577896665) (lf 8707745985290935238668) (lf 16577896665) (lf 16577896665))))) (node (node (node (node (lf 1106053) (lf 1711438234930479164) (lf 8707601871202370748430) (lf 1106053)) (node (lf 810742502000967812) (lf 878307490654584856) (lf 9076861052532334362712) (lf 810742502000967812)) (node (lf 12027736550504451858498) (lf 9371720694350722990108) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1827031) (lf 1130533257969762312) (lf 1827031) (lf 1827031))) (node (node (lf 13490004101) (lf 3162383) (lf 8781388851895389683734) (lf 13490004101)) (node (lf 1433647) (lf 963864884029186092) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 7527082324569524437036) (lf 59928820162635) (lf 59928820162635)) (node (lf 9003074085041038983332) (lf 1130534359494672422) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46732801122323) (lf 3350935) (lf 8781541981979301953572) (lf 46732801122323)) (node (lf 1499191) (lf 1144019869408149568) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 8855355985369596788782) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080994218401956012) (lf 1108015261108060268) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1677893641) (lf 3228003) (lf 1153030364848504888) (lf 1677893641)) (node (lf 499757) (lf 8855211858086892765208) (lf 499757) (lf 499757)) (node (lf 119311441764505) (lf 7822320312737077985344) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577880275) (lf 7969885227341442498568) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 872488965) (lf 9445881521099734106302) (lf 9445795893325266255886) (lf 872488965)) (node (lf 1035927981061849222) (lf 1143997876691820568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 8855247889082935050268) (lf 40136939708425) (lf 40136939708425)) (node (lf 140752589668572) (lf 1130537656284774412) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9887652997285959254020) (lf 3359007) (lf 8707745990788493377558) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 819754099167117364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 9371810775139363586092) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 138004682096696) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 3293511) (lf 8781695104366632828964) (lf 117110136283283)) (node (lf 100617327796375) (lf 1008918477656555596) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 7379562419573154644020) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203907735787) (lf 666607517010395144) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 972861642219094152) (lf 3309935) (lf 1108019656671526968) (lf 972861642219094152)) (node (lf 8523341879) (lf 7896017195049270280216) (lf 8523341879) (lf 8523341879)) (node (lf 761931) (lf 9371909865326282195008) (lf 761931) (lf 761931)) (node (lf 1103514964915290292) (lf 8781713103371979554824) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221601413) (lf 141304358904033) (lf 7969741118750436147220) (lf 13221601413)) (node (lf 1400875) (lf 900805692213452828) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 7822320292945868685340) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 90170355810340) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3408169) (lf 7231871364596804927524) (lf 112710479093893)) (node (lf 7717969971) (lf 864791188510081078) (lf 7717969971) (lf 7717969971)) (node (lf 122059348295822) (lf 8855446056262632734764) (lf 122059348295822) (lf 122059348295822)) (node (lf 1925227) (lf 138001997496390) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957885309060) (lf 3244369) (lf 1107976775717552166) (lf 7822230220957885309060)) (node (lf 3825639449) (lf 1080981565829988419) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 7896161325630509187124) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372026984762366017710) (lf 738665111048454152) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414155484147122316) (lf 3277175) (lf 9445777908613570691140) (lf 8117414155484147122316)) (node (lf 17248559293) (lf 8855301930079440338968) (lf 17248559293) (lf 17248559293)) (node (lf 1728667) (lf 8265096220299510841420) (lf 1728667) (lf 1728667)) (node (lf 17114783975) (lf 8560027917512914272268) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 9445624759837960749076) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 1080949679992627228) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 9371909845535072895004) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852630117) (lf 1153011674963247140) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171597) (lf 3375413) (lf 1098968476816965668) (lf 1171597)) (node (lf 64325255864341) (lf 918839888039215168) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 7379562416274619760686) (lf 5839167571) (lf 5839167571)) (node (lf 7584194661) (lf 140754333728848) (lf 7584194661) (lf 7584194661))) (node (node (lf 819738705199775878) (lf 3277145) (lf 8707908129171172032550) (lf 819738705199775878)) (node (lf 2056383) (lf 6715317487938654404632) (lf 2056383) (lf 2056383)) (node (lf 48934106603593) (lf 9371810780636921724982) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419363565) (lf 891787497708126216) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 352291) (lf 3441023) (lf 9076861042636729712710) (lf 352291)) (node (lf 97926090784102505085681668) (lf 8265105198911463276568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305037) (lf 9372026976508780085344) (lf 15101305037) (lf 15101305037)) (node (lf 17248985321) (lf 1062926485121794060) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 9445471634152094990350) (lf 1597573)) (node (lf 8412526040113556504708) (lf 918841536568459288) (lf 9076861061328427384936) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 7527055294175667142684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6510338137) (lf 1153059502443986952) (lf 6510338137) (lf 6510338137))) (node (node (lf 1138699) (lf 3195157) (lf 747680005273993238) (lf 1138699)) (node (lf 11142328850567594852390) (lf 1008913530458210348) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710733) (lf 9371756731943835041836) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047274567) (lf 1153012774474874918) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004465157) (lf 3522881) (lf 1044925280483409956) (lf 29139004465157)) (node (lf 31339772698647) (lf 918844280247222339) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 8855392014166615818286) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826572574827) (lf 8707493781512778776584) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 48929945329673) (lf 3457381) (lf 140746078945336) (lf 48929945329673)) (node (lf 12953559197) (lf 7379481339386699038744) (lf 12953559197) (lf 12953559197)) (node (lf 119311441666201) (lf 9371846814931498893376) (lf 119311441666201) (lf 119311441666201)) (node (lf 7852679253) (lf 9445624753240890982408) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1409392645) (lf 2105473) (lf 8707538824106122330132) (lf 1409392645)) (node (lf 7046750245) (lf 774708756574732316) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745223) (lf 7822239228152575868956) (lf 57730333745223) (lf 57730333745223)) (node (lf 876645) (lf 1130511268139532302) (lf 876645) (lf 876645))) (node (node (lf 11610988683) (lf 3490079) (lf 1044917583902015510) (lf 11610988683)) (node (lf 16174817455) (lf 878307492533633076) (lf 16174817455) (lf 16174817455)) (node (lf 130306960629901) (lf 9371846803936382615596) (lf 130306960629901) (lf 130306960629901)) (node (lf 15503777959) (lf 140754333728824) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190661) (lf 3457353) (lf 9076861023945032040484) (lf 99516071190661)) (node (lf 135801968320663) (lf 1080976068271767619) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834291348) (lf 8265006135112823734324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175194343) (lf 9002677715489687502856) (lf 16175194343) (lf 16175194343))) (node (node (lf 118757524668552) (lf 3457393) (lf 8560181070686570725444) (lf 118757524668552)) (node (lf 12953575607) (lf 7084369463003828371480) (lf 12953575607) (lf 12953575607)) (node (lf 1558297154291384394) (lf 7822338331533634011208) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 69826975162455) (lf 9003083039456151584776) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 7231862348606289805445) (lf 17248952513) (lf 81369229623316) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 918841536836894748) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125765) (lf 9371846795140289593372) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892515) (lf 1130512369127571492) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3391789) (lf 8560036937906308562980) (lf 1171471)) (node (lf 16308936883) (lf 918834384642531382) (lf 16308936883) (lf 16308936883)) (node (lf 1071978770662473870) (lf 7379508373079091216430) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13355938164705535279146) (lf 1130533262130511942) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 47832447000599) (lf 3375445) (lf 8707745999584586399782) (lf 47832447000599)) (node (lf 516147) (lf 1080987063388209219) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 8265105214304626065460) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946257) (lf 8781388844198808289288) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 532509) (lf 3187075) (lf 9003083072441500418116) (lf 532509)) (node (lf 614467) (lf 7896107267041817853976) (lf 614467) (lf 614467)) (node (lf 1810525) (lf 9371909871923351961676) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 747674507715854348) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 8707908119275567382548) (lf 11208351879)) (node (lf 11068532865973856010252) (lf 810742495423397932) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 6641611587432091074604) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 1130511269750145062) (lf 6778560549) (lf 6778560549))) (node (node (lf 1204243) (lf 3522869) (lf 882795692287361060) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 954868679756505152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 8265006131814288850990) (lf 14295916691) (lf 14295916691)) (node (lf 7315693613) (lf 1130537661385048152) (lf 7315693613) (lf 7315693613))) (node (node (lf 963870385950048390) (lf 3440987) (lf 9076861025044543668262) (lf 963870385950048390)) (node (lf 2056363) (lf 7822122132363240767512) (lf 2056363) (lf 2056363)) (node (lf 48934106505241) (lf 8855337975369133785142) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248952559) (lf 1062924286098341896) (lf 17248952559) (lf 17248952559))) (node (node (lf 1400995) (lf 734172511369134104) (lf 1044953867785797712) (lf 1400995)) (node (lf 117111747322053) (lf 9371954879332323426328) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 1130493675550572552) (lf 14832738461) (lf 14832738461)) (node (lf 1153056760913527000) (lf 9076861010750892507148) (lf 1153056760913527000) (lf 1153056760913527000)))))))
set_option maxRecDepth 524288 in
private def p43470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4df414b912308361b643ae89370e62261c4db538f92624c229c0c3e327014e362b290908f9f09a41c147cb891a1baa321c7cf0c861f2a9c5c6b307ca1f843f6842d224a118487f9389807a4bb29c3c1d920214e0602d9380a70b1ff43fd9129102244929c1c5070a520fec87f538188d610429bfc3dd0d52151420e537d855e4ab29bdc2af04694de600b80270d22149c2085377a4f224c29b8c93726e21b129bac5cd098121a64348922a6e719843ab5371930e269a976c3db0cf614341fd456f87ca118c976456d8ada172c2b7536b810e1afc1f2846300a210b430b936b036606b42b584fb08221a1c402536b810e1afc23183e5085a44940fe904b26d605c493b536b8c2e15040288181224e4244876936b223e1a1c208936f8b2e4db627d856aa6d71a74080878d06461f344ed8917114e059c03580ef20214da63ca86910cd54d9e28783faa6c74d849b18166a6cb1a4429392eea4930f8c9245363a6a224d29b0c6a90a9a10729afc1b126bb01dc04e43498d7601ec2164347868e0dc41a4535b919e4d664ea8898a6af156c21653558036005c0bb5353802e05e29a8c9b511490c563ec87db02f50c4618a836906214d3e30b84210acd4d362fa86110c6549de0439276a69704f42fe8538a693184c31b47c78c9a1f1c4ca89e113a54d1e30d8743106949fe1e4927ea68b0e341cb8c9282fb171c2e083c7107105ee0be802302f54d0e3ed92b2a68307ec02a8216a67f0d5c1a68355177d4cf624384d6a67716b4994471b8b5a1c5e42e86388ca31c6c3288716a67309ec99bc9eb11c72704471533584b20a8a999c695043d4cc629185dca65f0f141a0532d820a05e2995c64f0ca21d5a994c8610c714c9e2e784d6a63b491415148dfa63a237a992c68d24d14c8e0828152a643185c2ee531f859e4bae1b292eb13c54c764f389f484731af411c531b8bee4b5298cc5c10b8a135231dc3e30bea17dc20946398c76170431c531793fa24561b2892112294c56197931393ee24164ee8904a62307040ea530f89fa1e6a986c1ff04c600ca434c869125e4c1a985c0250cd54c26356930787ba106a417c2b1105e1d5a982c05b0a714c0e1ee807308394c064da89caa5ff0b6c1c148d383fa1ae4335487791a621dc49b841ea5fb184c26b52fb8d7201e411a495b930e256a97cd2e112a54bde49789df110d4bd622a843b1c15393e75c82f31c9d4bce28a92f193d2258e4ee8962a5df0f8c23692ed80a210423cbc66b101a1e5c2ee52eb93e6242a937c1f324de083a974c3ad07a54b9e1c68816a5cb179440a52e387b60fe2970c9df125d4b7e2e485db09854b766ce81e317c54b6e62381e316f540ee0cb818b034640ea96cc3db0ce6111c1fc52d78336143c5f852d58c2618ca969c105029d4b462fd83ff09854b3e40586190fce20e2966c3c310161f4442a8838a5930e5c380881a8967185496444ad895a16dc25952cb8bc2160431552398bde1be491c52c99016216c963c3c310754b165fe884117fd4b0e9618dbb108236e2961c84d108a37da960cbfd109a2f520abc48d101e186c3a4883b06e61baa0a8c1510036055a436c05b081921ae00a886d10d54a5e40587d11072172c3cd400da4662622000c00d00024a5a95fc3c910794af6343840aa5771a2436a52b983fa08d295bc2ad256b07f435f8234a5670f1c41b52b1868a15ac16d84fb02a94abe2ac842ca55b07f435a8234a55717ec26352a98f662012953c2db068525de02d815290e721cc4bb858aa5270704949483d901620f2118c1fd04614a961f181fb00ba00ca951c4fb0bb94a8634684b908154a7e2fd85dc913f278444f49af93be26ba4e6c87713994a7634a805d081d4a6e4c3892a919b041c1c1487b90f62332054c1c501514a6615582a707054a5e2c5926d07f54a564da8976a52717741b781d6a51b07f494652918bee4a3e24384c2a51b08dc35a86bf08f14a2e014817ea5131af411b5287820a05da459c5f911654a161d281d2a507051c09a8032828304c40a0803283a717f40e952818bf614da939c1c124e549fe405861b0eaa20ea93ec1fd0d7e08e293dc927112327544485271838249c24d6c9d5135923fe2fb84c2910b221447f527993c2249293bc6bf046d49d64d689d5124d259e4f9896692df279c46f496b932225ba43fc87f12d524264b78991121149ce2ff9271873e0752937c92b130e232a936c92513c225ca918c5ff246120de4058836a4d724944f089a2a4d31b8438949f193e21dba4f2c8fb13ba27a243ec9e50df621f44de877293e327c44f989ba937f052c203853e910322044df525b872a496a933d23313c549960ff82010705493e1d5924e915b279c4565263a4aa0f4a47cc9e711f149861f383e90bb9497e27b8552a46f48dc3b9525d8df609ea92dc5f30df6206a92cc2db24af09841d08382a4ab48d448d5253874604ec917525183aa07441d18152a49f0b3c197524d8be62062925c143037d49263488410a48f27f41e9891f910a247a4c9c86913261932922d241104d490e0b681bca48327e4476c9c111d9239e4f988e6a47f0414019523d89f614e291dc24d0ee548e63b7881b246f26f491ac9e713c922de4f988b6917f264445f523393e627c2918c1c101b622ce1d281d49107220c45941d3838204f40e9522f8382074a916c48d09a9) (q (ReplayFast.packedGroup 6 0x276c4f08917132a229c326801102cd1f263e490ec90ef1df436a47c9a21e1f244e58f5700f2436c35681f500ea404403b909100c20f7488f831f13a21abc3589123224e0a6c2a6887693a31f244e58f5700f2436c03b9091063e443c35681f500ea404403083dd082e10bc88f89d1223a10cc2a390ff0d0e1b543be9123053621da4e8c7c913963d5c03c90db00ee424418f910f0d5a01841ee911f0fea1fec89391250a9a1e343e693cf13ad272e3e48017004e443c20b842f223e110421b911d21fe1fd43fd8687270210448769127224a412c18885ab0b2a067417b8241176e436c2a68083212126ae4f089aa8f93443c1ee8417085e447c87687c9223a11042198f5721fe1a1c07c901100de272c36a86990d6a1abc35890db2246449c0fa829b0a8a0c8443bc8770455272e3be84d891a3121c2ee47c9a1da443c20b842f223e1fd43fd9127224a1aa43c693d11eae4f1c82582f727aa43fc9e989c513be27443e486b50d5e436c8918321274d1f263fd912505ee443c3fa91270d520f749eb90db00e60c840fa87f5224e1fec892878d0cf64f4c4e589c5136a277c4cc88d113a2193411593a70f921b5c14b9123103e1df43ab53d7a73e13769be84d989b2173426e53d580a21a1c97785ab01394f4e33d85130f514f468768417223e10dc87f86870482436c35a8417085e447c9cb92aca79f26d449a841ea79b03949e5c9df112d26c64ea89b0a78f06cc9e353818d0e4e029e0c8572763185431b53938c3649829c0c5292701242e4f9890b06c927669c98f56882f276420b53638202062456dc50f008e04aa295c52b25de43fa56cd3b1272927664ec8077212201d49c349d9a1da3d5c4ec808300fe4f024ecc24121b525e634186e10eea1c5231ec63d260d19064458917127210661ee8418883715341919362882f106c7ab911f082e1acc1f28469085a150487693c526ae15942af911d224e190404e8051009a43fc825850f03422f742c593c30a6e1ecc4bc87f70bea2ec44c3912917c20d344ec88430c85190635983e508d210b49e28565224e4d5c88e90ed0c2e15040c081ad02e205ac82593c921b64e343558ad915b6190404a90ff00661a1c074848f0daa1df426d53c983fa49da0eac3e503fa08d493b83c50fc20d142b5836905b60b842e184fb02aa00cc05e81d4a6b74d6c072538b8fc20d1a29fc1ad0139105e20d8f57223e443c87693c527921b2c238846f223a105c86d81a721fe4474876938b223a1fc43f69129224a1434313858f12e6278407d89251fa6010c976453b8a76170c29f4417a1da069c0fe8237067e449c2a286a9062e0f7420b46418a1e011c2c5897312f227844c3892513b20fec32087cca793443c9e293c921da4f2c88e93cd21b60274026904b03424f0c3f6938ba716449a9e6d11d221e07f435a8237013a0cfc028804d224e43fc82585450a1e06845ee8bdf09f614dc2e08566a7970f743fa87fb224e44943c6809d006a014402690ff209619ec17b851307f61f2c3d453c9a1da06040d881ad223a4f2486d938b224e026c9e5538b8d5a01cc2a2832127164dfa9e5d04b223a43b43f887ed225218e489283110c4e0bdc6a453c9836244740c083dd03fa1ad411b8317067e449c3548545082f105c9c5c937125e261c4ef89d912e21f349c5878d224a1fdc89453c7809a02729e2d09101f24e1a9e1d04b21da449418882f717614f069c39090a77f1f842b653bd8336412a9ddc3e308214ee6026819920954ede0d3911ca76b0a6c9d9d307276303949ac8932a75f17f40e853ad8ba617342b3538f924a2784039938ea73b174c2b349b987c6015c9ce452b8a5214ac4dc90fea75735cc4268d8ea753121c26d53a78ffa1fd43fd9129224e4494410878d0f914e36190831f271a449a9d2c191035242449ab911ca7471b6438153a1a09604040b353578d660f942329356a73f0ab4956539d897a103a25dc4bb096e17729cdc55d0bb94abe1f286b108ca4aba9ccd123272b1a94983538b8c4e16324e6c039011926e633d912491331f443354735862e08da397c61b10790cf619c833d0705106e88f872f083643b2323c4610da9106e9c591270d06090486d81fd0d6a08dc11a937d0f060c5c14b82ad22461b5480886a300c6106c88e81a91132443c23090ff007a0234444888b13c2245c49289b913b64bb489287f7225220843e486470e69106e9be91230d4611943fe87fb221e44a489283dd083620843c68937139a1f229c5c6830d621fd488e90ed048206a444c90db221e07f411b833f0f064e2c84886d5124a019423089e121fe222401e808ca723245c4ed538593c2265432649cd930e2762495c1fd046d1cbe39793948f972734495472fa7221f2c8909385223a43b435981fd046a0a5c89381a926fa0ab4891901100c61cbc87f84610d0e4e62397c6a30db200f404688891116278448b892513724bb489287f722521d74410872ea7331acc9cbc2c10da94e169c291208f971acc1f28e6321da090486d81fd046e08d49be87e10faa0a9c21686d10f9619aa9c8d121221e4e4435a9395a1b64e4e12090eca7234e4488e90ed113301a41ee82410352436c0fe823526fa0a5c156912320221a9420d892f1266277c4ea88871132023400180e4a72301a41ee87fd0fea44a489390ed0d52090486d81fd046a) (ReplayFast.packedGroup 6 0x5c42e2841b013a03ec87f804d1fa60744225904b03922dea20dc00b224a1afc0d089d100ee0f9421685630ab600443608e611cc61484402400b93a2449403b800b035a1084996412983fa2744892807726f5002e4e88467223a106c86d86bf03fa004423190ff085e449403b8e611cc6412c023850f114624a44da88a1224e404444b800b24ee08d456d8129066e0b9c0e3929905760af41d348978022228c49189df112e1afc0fe89d1224a01dc11a829701f6272a893c6bf22462742892d3c513a1448e03c81fd055a08d2296c5c509b5148602883e50d2215bc207852d0a422342848d2ed24da163a7abc75b0d8914ae2df83650a56260a451c047114526e623383e50ab20d22492c5c11227171426b47c98d1a26e21fcc3c524b1062620d81890302004488789d121b601e43e483f88e67014404e452b9322244a1fcd0db124a062487693b721da2744825804d00f206240c08011221e1a7c1ee852b278e11b407d80f921fe3f4c80880430142063439983f9212124960c4819921d906264e88189124a06b49e249258836436c4e8892503124f144e88079009a00443608e61020a02744ed8473100a03ec1f186910a664b4c20985ff24a12496891818887f324c449b89e1130e249444789a727060fe436292d30926129c3ac81c71ead448e2a689d1278a274403c81b3009a4d7c2ce932c8a572744008866d0ce614aa4ecc1c9017124be24384c6914f0144236935e914b1b8491647c9885e10d404e805121fd1cd630c92be8a9b436c20dc011048643b20c4d10f0836004488e90ed13b2004421f904b0d3e0f744e881fd00f2153489386bd0f9242442a3841d126a26d4452873503111f26825854d224e274403c89da8a9b004421f89d10a8a4dfc498892f13c2277c44789710b16141c288850f224a43fc34883e300a2104c24989d101f603e47e99011007e072405080b8883743b48258011221e1a7c4e8841b086a43fc9b29125224606c484881010a9a449c4ec89d103fa01e435e823501f21f222a6c78d064615340b387cd2722229a891d0ed0022276400889d1221e10d487f8051085e447e03c809c883743b4008841b13b3090c86d441ba096274420d90910362276487f910f2242447c808512181f2274288fc047002219cc4e880770d3e0f743998931126e27844c38925111e269c1fc86c509261d6407d8fd3039202842538f57816e4484136865093b707f419f92888e6707f43999395046a1ae489149d993a24d9423693c2883743b4825910f13a2040420d912713b6436c03c89d893b7090c00849d98d7a276220dc3dd083527660fe8235055a4e1a4e9c5d30ae127460088f57049a43b24e5c0e501423f4a4e3c29701c926ce24384d4932b24bc4ef8887011925864f3896091470f6c33993668daf0f7436b452f8a5e4cc21fdc3db07f51f2615784d88473020c0fe833f04711cce15793988e5b1a7c98346f3a79a221a36bc54708391aae3aa92be831304040c481668c8715849cd4417810a4d5a11bc4d10bb906861f280850aca10b2008d11f0f921acc1f28417085e43b400890db03ea068403d842d0a824e3411b911d0c8619b434386850d0643fc892912107b6143439991270f1a1b5c35587cd13a627844ca89250c9a1bcc1fe46d7808603ec7e94643a1da004486d87c9223e1acc20b842f07ca068403d842d271a150439991270d561b543ac87830efa1e1c890912322521b6441086430dae1cb2399c7c9082e10bc88f86b307ca068403d842d0aca4f12208c5fb0a7108de876801121b61f2488f86b3082e10bc1f281a100f610b49c68541255e449c35587fb224a1e343e689d313c2271c9ea93c721fe412c17b93d2834300444ec90da802343b488f87c90d660f9420b842f1cc207f4043842d0a82004488e8411046a08dc18b87e1224e1ccc892878d03aa412c18881a105ee228c028936b0139228e8259125223a43fc286853b27a62ed44e78171122e4244451936283ab0f94043842d0c2e013404e81ad03a91cce14b911f0f921acc20b842f0fee1a1489486d50eb21d1c89186a31042190c39986d793ae26d44d944118f92447c043937d0f9243b40088f570dae4c144e8912722461a8c892878d223e447420b844d21fe1a1c3e48087274a1acc21783e5085a15043e689db122e229c4e584fb0abe1044848805b00ca4e824e5c7c9223e1acc20b842f07ca021c216911d089a43fc34386171396447c3e48087273d4c1688f84170f92021c21786b307ca10b45e5c7e127911b5e88f87c9010e4df488f87ed224e1fdc8948011223a105c22690ff0d0e1f2489186d713a30c5c9e446d790421a8c88f87c9010e1acc20b842f07ca10b42a0864313ae26d44d992ad0daa0a5c3ac873280231f2488f86b3082e10bc1f28087085a43b49ab87fd0ff616842ca9091224a00447ab93d5278e43fc825831105ee061c2898bb48023447c3e48087255e449c9ab9091064644943c686b3082e10bc1f2842d0aae185c2a081fd274a01944e891230d461f3400889db21fe245c9c088a7274100468919125224e1e3488f83db0cf61b5c00886832241274688f87c9010e4df236bd1250cf60f6c893878d2252447c3e486b307ca398c89188350d4620845e58a370f8e1b5c33582e30f35272e26d85c5090e103c98292bc80231a8c36c87cd13a6))) (q (ReplayFast.packedGroup 6 0x151c34f841d126a4a54312858c9af7401403d83491336407480483290a920d1c6bd49c393861a1c81cd34d2665270e98488a3260a4dac0d99365124a07440ec83112072422c84c938313854e1e7e881c920914e0e7e381c920714df60ec9092a6d74c149b589d580f227529bdc9a10d894dae9828913260a4c24451800b26d24d9c9b1d08b21d64d8c8775369a11243649b190dca6cf26d4121909522264d8e31285471b994d86346892ea6b7189488849b5936a43ba9abc53324914c16028807b26094d3603d8998a6134d3403d934726114d369848999268f1a1c999c87709b14c26451800b261201ec03c927724b94c260059309202a49744cd900b2663090c80453099146002c98489d524ed0aae0fe805107c64bbc206864f257224ac15582a7068a0b84019930f891602a272ece5d1cbe177293bd27708764bea984c051260b228c21683490c9e4eec2d581b90a66201297dc1d9212949de889927704864362967c1d921114b1e0ec908aa57f128c97152bd8c7a4b8a95dc7750da9233e80784312019228e451801b00ee05e404a88a28457233c11552af9f96128c86b52a1a1d2128c7e65125a24a444c22390fca53b3f5c2238fcea49b114422291029147228c03b800b249a266404e935f030206b448990ef21d6411431284391b9a151487c89cb21aa01cc49a92950fda163c28890f6a49b4d7c9265289a49e01ca93ec6b7085949de878843b21d5497680a843b201d496680a84472019494686f844721ad493e97c84f0a49b4934489800b133a24944518077013a03ec0d68fcd21de41140e881c90c4a316a926c8a300ee002c216899b0d6e2774916d0f5201643bc87890d50ec60a6c31284511a160b046e8512989464b62893c8090f2a201a892c43b0862440a890c5cb0ba6135a88ec3c50685438e2478032a09b02f401948c58142072401f80b903e2231444949f38bf20e8c98849e790a618e24f0c5f903a126764ce9111087644aa4efc5cb0a71277696a86130a59228e03b88a313af266c4eac4d913830abc4cbc6b92571228e03b80fb013a06b49af800b11461364489892503a2265c43b86870d061a1426583110a7626fc4e08625209a3f5489881c913870bdc61649c198b637046a48dc702463f142519046937f26fc8888431220126fe222843921f9265e4cb89b5a1ba090c89549978c4a267462d89590486413c0e48fd692b3410c0e48fca914710541f2842d0342266434c865f0c9e1adc4cb89c11146090c86e48a38302002c3128451136a1d64278895512b2090c93c92952086228c2c790d70a0e4eea4dac00b08a218944df89b4938300cc24780a9046a05fa4dac169136926fe005824321c61d8c9948dd0936b002c228824321c61d8c6ce83511afd265e80a90df1fae265c89b806d01420a6c9ad822a9353184c99e499f97aa077c5c1499d88a210e4889499b8d7e10b24ccc6b30859265e86f91130642068489c4913a5aa184c48941d58d7e0752290c4630a4126460e0925088d711ac9ea498f872e497243bc6af10ed261e1f19368930b0f749b0482f8efe20ba4c1c5fb137d083e0f9820e87eb0f6c1fa43f787b60fda1fec3db07f924861a5924e845707d4115441d87ba107220fc3dd083d228e22588a2916b248445a4941932225024a8c991131d245e4c88950913b245c44e4879922e21e244dc9171135225648b88949117245c44548f5930e23d243ac98710e924de4c38936918f261c463468193821a024a7c9c1129d24fe4e0893e91b7270446d48fb93ba23ea46cc9dd11b124464f3891091e3279c478410393ce040a4a5c9e712951b7e4f986de928727cc4a1490193e62402438c9b510e126064da89d6918b26d4462490f93aa243a4abc9d512ad230e4ea88c2921b2784486488f93c2223a433c9df10cd1e4e4e187928dbf26a436f4681933e1a02326c99d0c9925fe4cd864c92fb2664326497b932e19322dfc9850b7d251e4bf85be928b26042df494392f616fa4a0c9830b7d24464be85be890b251c242490f92861212486c941090923d64a2848486cb243c1b248f392220d92478c90d06c90b6647982d8913b23d416c487191e20b62081c89d02050056438801490df21bc00a486790ce005243ac875002921e643c8014a21f07049d750ff80de4e52876c59126990d261f28348a1b707ec999504b83fa4bea808c80d261d3f4e405934680e701cc984486d87c621b2731c80b258d39861f192a095b70f8c95e49db8d6a4aea459c1c11165043e0e1810e8f3720343cd426b83fe09aa41ac80b106920e640588389077202c41d423383fa08ca0e7c1c1039d07460e081d083af07040eb421f83f6087a10ec1fb043908660fd8218843707ec10d440d87c61032209c3e308251bae40786ea885b0f9421642e584020b92282c3e90a09085e0fd821693a30e64926440f87c6103a205c3e30815272e04189da8d57186c35541a18d760682450c07f273d225e1e392ce8ac7021c93e454d87c64a7220dc06f00e6402211ac37906e60d0a0c4c0330cba08d2005c00b221e06240379121202100469e58922801727440088467223a002c0c08421277a2744892812980ee4cb2008d0ed001606044e8912500ee4ee404e400b93a2153435f9123224a002c4e8807707ca153435f842d0ab644742b181fd1cc20044094927709b6) (q (ReplayFast.packedGroup 6 0x3fc804900f08361ab40258469201e11c4809842f001608ac80285471f8a4a7420e422b8016012c23890130c4a11bc8068469201e10bc03b822b01f63f0c02184a3119e066c43448cf80ee0fdc2878869a65a400a1fbc58f24da0fda31ec07325f213aa115c181035a08ac80140ff809604a423480ff21b201bc005847121ba10bc31e90890a8e106494e8fc48c7b012c07f812908e2437423790d70016189404d842f00ee03ec7e592af0142010c9968959111908ae023850f0b1e25cc4b8927925c218f41fd40ff825208ac025842f001601cc49a92951266255c498888f127201b40fa847101fe21a407d8fd50142010c25180b903c213aa434c00b009607d4036842f00e624e44998957126a4a5407f809b012203ec43488cf0a8e3f16312818f0b1921a60398935252a24cc4ab862509d6128c434819b265a3f12434d32d10d1276602380a109462762467cfc70c4a128c27548698c4a13ac2c784a30a1e3f1207fc3dd08de11c421791010c4a21a404880fb1f9e02840ec908d265a05e482380ff24b921a60c0858f0b1a151c2a2908d221606b482385110fda4422115c04b025211bc2348471085e002c88890fd0136024407d8fd10142128c115932d1385219e2fb863084573f440219049270e143c05c927b07ed04a6025800b10ce04a41159009202a404c807846d201a10bc07d88cf1f851cce1e38382845704a4433804b085e002c11584730e66437c86c90d700de1a7c983893124f2137407d8fca8e6710bc399901725f601b412180fb10d1405e039893907ba01b40fa81b101f621a412192768e671ccc889422b88da26d2094c867009615cc239812920124054807822b0836405a94ed2951269405e0058051009610bc3129307126624d49708957252a2684275924d0926405c34684130a0e163c0d3900a8253012c433857308e610bc005812921be4364037869f260e24cc49a92e112ae4a544d0924d21c21a34028862509d6124c20985070b1e069c86a527780ee03ec7eb80a102f24cb407f904f24bb00fc43c52598c4a002a928c507082504a6433804b0ae611cc217800b025243c48898073126624d44ab929500a218940d384eb0b1e124c28384130d1a03ec89a84a51fad04a602588670ae611cc8948128a49b19bc3b386c4a1371a3420941298016012c217862500a2426c12190eb00e624cc49a8957252a13c42758767092643cc34684130a0e163c0c781292115426e025842f00da07d404880fb048643ac8228fcd07ba01cc050803f127221e407f810102f2422a433c04b085e002c233846310ce437c86e80fb0c4a435c7e592af2135219e025846308ce10bc0058867202a404c80680fb249a3f0a80dc92712ae1894275488d89d602e444a895c90cf01b40fa804b08c601ec233842f001626d480d912924b203ec7eb92c70946010c05083db24a2219c283850f111a413c05c804d038e4b4a928c3db0142128c4339250a4b3090c07d86251f9a4a8484d525192460fda433c86701fe05e2894c09b0095275e23690fc90d7058443548cfa71e1372451d2e100e522462fb84c08023039400883f68097012c03c89d690d343c47e6886921d1137602191288097228c46784dd269a012c448900f20124014805831f031a2f045ef83470a8e1fd480950978cf60fea467c8a3259e228c02584dd269a270c037800b01f601cc498893324f24d640ec8fc70142039414d909710ee19b4343908d00864afa26ec4dd26111cce12190ea89bb228c963404b8096002c44884dd269a4d1c46744dda4ba4af492c404b809601e44cd873300f21372399c04b00f2266c448800b0e66449289cc051226f1a1c207404ba26e012c45181d900164d1c98251378096002c45192769af7173431b422b8d421ab4889404b9122228c005807b0692266493e842d0d3235ec035809d00a2012c928929d014244dc14d913901ca0ca49ac822aa27344e4223910aa26f44dc22391069af71ccc6bd52bd80a2425603d809ca11f0e7c91749c383b2423a448c0fb112126fe170810e9123228c00589c3137e06cc84a933111223f0c80690030946072495e53338bfe074295ec92503a24a3c62a48918016270c4df88a30366425499881d91f8e423c84693830142010c251806f0172223444892e1124e4af2998c07b1332266c9639309a0164cc480a52c7a58e4bec12192cea12b425492c934d119d425684a81d9260b423c218908ca12b01ec4cc899b24a2406c22392faa037440c12190e89af74254223908c937f270c451800b137e406c7e1900d200a404c6bd900f00e2151c9849015001626fc982530980861a7c8949377083942662fd85370ba6130a81cc5cd0c65406e005901b269a270c4df88a3124a448448990390d0a14d49be81d9211a4264312850d1b8d21a602191290d3e21a280dc00b2036270c4df88a309b2244c9b1808f13824d9c9b4504b855e412a926c625245b128c84dc043225213ac80ec957124d406e00589c3137e228c03d8349133649f400589dd068e48b40ec90932136422431283211af926fe4df807b1332493488084472255270e028930913863f0c80e81b326ca400c805901b0622072417b8c2d221e07442ff840ca03b228c4e193090016404c80e9015260b404c4519005269a403c2a3800b0c4a244c6e6501da00a06046bd900f00e2) (ReplayFast.packedGroup 6 0x191a80bc69520313ffe02c869306120872435c9690a9d191602b840c81771a5402e841280c700d481a80b71f76018c3be908c80c700d415786b92572020c0438017016e3eec84691f707ba434405b8fbb00c602ec8d88247032244fc80b8fff006e02840468889110e4b8498384190c8a21aa05dc0b71f7610bc21b80bb0da9406602e93ba9e33016c9ab4f17895e2b664a78944899b1a1c8444237899a08da4e3c67f25c5265624486ea911f1acc36a43f985b60d1205dc68723b500d691380b71f7602ec1fc80351ffe015482343f9802e006c00c80b71f760fe48ed844924190fe605b8fbb254a411a01ac88f243e00d400b80b71f760fe484246f381420a6c07243f9816e3eec45092ad206a0a5c03180a115b247dc1fc86f301190fe605b8fbb138e02dc7dd8417236206a490b40bba44e02dc7dd90191ffe02ec8468995227e02dc7dd8f191e2e46c4120917f07f2021c8fb843d2419265605b901d1f7502ee05b8fbb0176223c90f8995208d271e0c590d0932b02dc7dd8f191e2e2654868908501060fe24cac0b71f7606448d8488f816e271c7dd40bb816e3eec01b899523ee412481a8063011a2224443888f279602ec846d21f138f09348d840bb816e3eec0508063017644fc11e917f010e271c95640bb816e3eec01b8689043609b405d84932112476c251920ca11311842075049816e3eec824921f114242168bf904f848246c2824c081016e3eec12292b722fd265605b8fbb0d4a01a401b8995260d406605b8fbb2032411e89f901d848e46c280cd1b1202f02dc7dd824d243e0a2c449500d92ae13b24ecc963128d256616d83c50689233e2e0856a918b034c26248c382d6043a449c6890435223627d93208c7f17ec497458d8b9618ca235c7b30a750fe635a868912564ae410e83f904350aae34a821c816f4834446921701f240d431f80fb016e476c2238431243e47dc20b858c816f223490b863f085e02dc8bf807901f2014423588a7013a487c21d82ab23ee165c4cd488d8c7e10bc05b917f00f21144222921f23b64ab435a8687272d18fe05b917f2096489c03c80f9206a18fc8fb806f21fe24c4499927926b2255c07d8fff014248340728297255a4ae490f864f0ec6137427691db09260144207846d119e485a36bc695043518fe36b80f9206a483405b917f00f218fc312921708ce266c2ad858c8c7f256484281c901f240d490680b722fe00fc05080ab00f2223424984a323b60144231840d1336443c8768c5a816f03e481a80b70b1b076486840b781f240d431f920d01f63ffc462921712b242140cd81c90c4a00fc05b91f700ee40344618893252a46c4121858d243e15044cc48c392b2421407d8fff007e03e481a80a1039248344ec80b923b6124c2a69139227e08fc90f40b7814201b4039893112664a24447935911861d6405b80e503e209b414b83cd0595265e145821a81ff03fc2a3887390e624d2462c63f118a11b4233847123b647dc906921f00e6265c49848c5918a46c2807c04f042d231690688c50486487a31fd20d085e03e431f921708a210e4222921f23ee476c03d89990d0e44e443b90098c2e4ea231fc42f0c7e487c462c7fd2456256484280f9206a03ec7ff8629236206641e888c50926128c89c91da92b301344ac9217036640248fb807b08ce0272804c959242e013407c903501f648347ff900f202e45fc825900921fe489a80bc959242e483480780f9206a03ec7ff804d201201ca807c43b0862487c9c091daa01324c493c81d921a24d7c453847123b6137490f495981f240d4026900921a206b480791f700de01dc07d920d1ffe189421c80a126ba25648bf904b244e43fc499935912ae039427882970ec64ab490f4959887206b403b804d00e618f449a84a3252a476c237921f265a150411f913f0d2a2562807c07701f648347ff8625013a4036906842f08c611a48ed922d243d402607c81d92069401609d83a3200717fc9174997a4f2137436bc0fb1ffd18fe12191b08997240c19744c5898a171426542b5a51e121c143c5c109a904a615a899681ff01c436b404b81fe412c26c80ff00f21afc094804b08d24054233842f25720a5c825800b2026189431f9018814f0a1c37280a68023028425180109fb7238c4794fd785b60c2a7eac6bd25713f462e585d309b53f3e1cd830c9f971ecc3d8841293ab17442ed84d6825304a407f841513a914ce29984129f8f06b499649c3882a13624a9c6590e211ba637480a7814e09aa20ed32d211504a6025841d0252254c88984712221254e2338469225504a6025841d025203fc03c842f0016254c4e080fb222e3f1c7e8495380f210bc23389c101f644bc7e38fd4883b002c02580ff0ae601e489480fb12a618947e5911308de10744e14fcb80f210bc23484631fae440c0508043094622340e4904f265a4bea4a9c0ff00f203ec4e084d90016012c07f80791382189421784630d7e4ae414b8fcb0c7f1a6c3b184f112a6255c4d789a50e6218fc3624fcba20e48b47ed4fc78ec61374251822a9f8b12544a14fc3a4d61b124ebc9a512ae233a4acc63d0b12124c92848cf8c4a13c220ed32d21fa4444005935b2092244c20e92d690d317d496a441d924a448429b441b89424b62115d01d09d904a6094846713ad04a68888463220103fe025812908d2)))) (q (q (ReplayFast.packedGroup 6 0x50cc0ee8b8f28622e7aa19cc0b183a50c612c822311e54df65d881dd185923ce1da836511e62414476937ca85f088c14e542d873e4342a15c9e505f950a62d88638a84f17e49a454258bea4d222c8c5f50b21508e42a927ea84312bc2dd862aa83f09dc1b182fca83b0e7ca0dc111039d5066a09881aa82f04442b981bea82b0e7c1ec541384b2278c4f588e711c65046440829f04ee08fc3b5540f91ca503644181caa8170344939540984b209eaa03c701280b17bc40e54038bde4b22998c5f92661500624384c0a7ff23ec47053fd87120d5410287a707a60d7c17e53fb859e4fe63d3922ca7ef0e241e9891b246a4b229fac74701de136a9eec71d27b94fce2d892d4a7e3168c38b53ef8b464c6a9f6c5f927d7214c9d853e992c614629f3c1590aa54f8624793e0a7cb08b4997470d90ea25fa383c70d0e0e19aa9dbc3b110494e7e1aa92e8a66321749a452898b621c5a7f5c5f50b1b168c96a449787261e9c40c43cf92d6154a130c727247103ce94482c3079e2f345778af30b1a0e9491892851b2a365c2f480f31b364cc43048d3707261e9c9cf9117019e17140e78139025a21b495782610ae616846cc84f70a32257c4b1894313d2207424d8497093e3faa130c7a7072618242f481bd04c236642ba84f70a32257c4b1894313d2207424d849f1fd94abe1d280cf039e04b409c91170b8a023c019930d116703e4054426187262bcc577815902de05c4019930d1ad602a41da82cf01be076c45c88f9246a0c0440e82030dda0a52079c58d250a365c91883a515e62bbc2fc88b3245e04ec69b80f31b32166c0b781bd00f61e9c9df8d6b069a4eda079c7a7072636542f4860d0b624abc41f885d10a620646ce8d9f13c60ef49198827104a1c7439387c319ee35ac13080f3078a08b415b458da4ee16c42c653e38e8620ea2c6cc470b1a49da9edc60f13ce367a9e1c5f70c6529660658a58a64313dc6cc458d873217cc9d7858d0e2e36722c6c58d1036278c919863910a6367c1de860f104e1c7439389dd01de33da2c6c6ed0df24f6c6ca43cf8586077c990927b24ee0f3c2c68c2d0b624f0a62ac35507a5163693b85b10e2e077c93b85b10f3a0ebc62e838d109a31542c6881b27bf278c919863910a6317c30788270e3a1c9c60e93dd81de27722c6c5df0bd6315c0a1858d0a71315637686f918aa4f6e2fb80d325f50f3e99082c324ee49ec2d883cea79f1c9c41343cf83be4c849e78c2d058649dc93d83af079e18e441f838d07a6246c91a88191b7f177c96a4a59817e00ca1e7c1df07a20f3c52c860f13ce317a52cc71718ba0e849ed8c5714aa29649ee92d5027e04bc2e285f71b7e278c45b93df011e00cc98680bf27c303a405453df94aa29641d781bd02b2076c06f93df00664c3405f80a8a7bf05b41a88c3ca7bb295452c83af037e06e4047809502b20d442f58c3d103205a40b889e300664c3462c88b7017e13dc0ed894301be11fc05453db82860d4461e87b327b30b6c18753cf83be4c84161927724f64f3c9638c56a7af173426353cfa6420b0c93b927b0b620e1c0ef9321058649dc1d783550e2e31742f5884d279d4f5634693baa79b25044f65321a5124e1c1d281e7075e077c9908be12622073c94285df0276371c6a487a7279a0d549e8c38d279f498c40c53cd909a0b1c6e853c587a6495440d53c38f4e21a462b53bda25212a29dcd31310494ede167939f0bd648b49d7c83f0c714e9e0a18538a6630e8493b813b266122ce2fc88b2a74b215c31c53a18df212a2459c8b3245e014c061812d00654e7e0888123188e0e94998522d872648b440c539b920a22ea9ccc691081d4e5e11985630e9e13629cac6b904654e1e1d29386a7231854319538d89fe043a442c965110a0c0a9c3c5f9222d49de93b8c4703ce316a9c1caf303ce2caa9bec32b03b20a729b5d23710294da6376881aa6cf04ec187536389f615a29adcd7d03c230f29a6c4270cd54d1e111832ca663033c0e75321819e316a984c8ed13f2210441352bf859e4afa982c5c325a94bee81c84c6a5b7044418852d78b364b52967c143061d4b1e2fa85a525a94afe30783bd0e4e088c41389f713f2241447692bd8656076415252b78e4e27c2957c6130c6936fe40b88190df217ac6df52a591da241a950c9ed12a218aa944c18103c60794161927b251217e46cd529d810a4a1a4f8c9f1104d4a26944911724f54a261ce83a524f74b6c0ef81dd179949de0f081df1b3549b642086fb24b6497699b8276a4a30b3c11188f3247f23b414f522d93ca0bfa915c149245d489e4a089faa43f258c28a52178c22166431a520d8f8620928fbc861227d476e167890a8b2318442c851b195b212a28bfc38f0bd202d409181caa27f168c2fa86348b23164431a512f8d6a08ca4b5c96b13f544a648b89eca22f033c988511380b2085a888c3bd03b620940ac87b906893c7e78f8fd9048e3f9a885c6890431441e2fc9270a1ff086410b864f002e4ae286cc5f9262143461df83d8a12f1a24846c04f04354216234934ca09f014c0aa81c1039a1772824c07d247d411e4a1895f0a350b9608382e4816f0a8c47688f280c7144c84b403580c600d405b812980fe04a27ddc90b11ba09ea031c063016f45fc05b904f1f7540d602a821aa03b242c4f18816a0331a4c10c46478d0e) (q (ReplayFast.packedGroup 6 0x4fd4a048cf69b7f20fc4218d9f0c361d0c7e984d509b61f5c3ec8dbea6fb11fc2b98777107e212c4218d9d1b3e1d0c7e9861b0b42135426d87d71b7f020421647778bc64a84964450b82fa03cc6df85b103be32ac9f985df0bee36542fa8d970e0202d42e285c1072a18e441f945d13d627b4471894f1106072c08881bf012a10342858777281233dc9fa865101f63fba3bbc4950a1e48047fa86510eee4df2285cd9519561c04258850b27b62502a2fc0ab01f951760ef925b25123672a2dc83f2851513e3a2944e9b7f03cc0be94331b7d51669e6881a99bf1f9c66f54578f7220e2a2ac15901be076aa29c13d0a6d514641f9348a7bf05bc0de4dbf988e302c1c483af0b621c5c62e86fb109a4f7c6df881aa7bf1c5c9ef8c5ca89f0f2441d544b8bf2494aa24c0d103a150ce2d8943a9a1b037c4ee4b7b8786216c9d842bf920223da0bec0f316f605f4a219433073e0afc1648cbc857f074c15f80ab039e49cc09d8d0d289609641c78205059237246e187010f4e09dc99b9406857f0afca24544d91ce0a72a24cd0d07720e5c6868259245e17fc0e794492896513442f93b106e24d9c18587b1206951366e180c90e023eec166936706161ec410d54499a1a09640e9820504ea238c16489eb1b92370c3d39406857f044409d82bf289634341c782592891343616482bd1a19512e1648d4aa893074c102827511c2238c47d89eb059237242f09449059e35fc868883f092d51263d38300857f37446a482bf10be0e3c68590d104b235f4a22c2cf04460d34479543f840609d2a19c2c91ba2078462e46bd8d7a08caa0cc7a705fd4df607a84daa6b710a499e50c991ce2372818c86107b1360603f82309af3096437e80b504f5353612c8223053d343e0d0899b0685342686481d9206134169f489e899df1c9c6424cdf82e20d12642c3bd0c1e209a60ec6150c691e6647d82fc83ab0bcc89e417d96f603cca22817d107e21543cc81d5057a30720eac7592816194415e8d0b1a1e18241de81d51909317e24780a883ab0e7c15e940b1a0a13942f281d31a0e070437d83972592278c4f589ed2466238c4408951104a1dcc31587b90ae615d4684919b0492317c13f8cef015605c49df81cf037a07541a34c5f84920d3413f8cdf015632523ccc17d10aa20fc6bc839f03a6502c6c0825918be374c3cc8dc50bca0e5c96489eb11c609ec13b80ab040a073c09d8d4c98bf317c2f285eb1b8d360665d8cbf0bca317a6bcc17d10aa512262dc0ab04e905f615e8c5b07860f641b48385073e0e6c6c08c1d077209646bc8d490df60814a1b8277059e23749ad88e70fb605f41a18221287d35e60f08c2d0bca1bec425820524ba206a60ecd0b03c2307262dc2bd0eb2316c6428d0b1a1e07844238c1d2816341432886fd1af1325609d81ce98b732542ef875918b6502c3288c5f0f32374ca198dc49af313949074c5f8772183c3938c5f1976210c65c8ca38df213944f84c5f8e4e1bec1cb941898b70ee462f8d810c1e096465190d126b6316c1ca8d78a48b1a3c10d4c5b8e4e316c1118847248a0a7a64ac2bd26fa3254a24cc5f1b020e5c6bcc727077235e462d94478be61beca0cc841283135e639383b91af1328e1c2839b1945360665d81e11815317e62f81e11ba5328e12c83b90e4e328c6bcc8470bca1beca0c4ca398b63524102926c992b0ee41cf940b245e434409d8c951afa36046518d79257f18244238d458df6511a64ad3111a8a32ec65f8c95069a211c95f4d4581560ee412c86fb1a8a0e3c1678fba9a8b0ee46a48d4d1a8a1824423944789ca4ada9becc851a16078460e839f262248bc86880ab0df6044409d8cef26fa337aa22cb7b288716c4994517f872a45fc3d388b513de501a9b9c65b26e551062f7881aa87717e496a541184b23eea3ccccbf28161bf46e242e58f320b929d8c39b07b14c4e98988289783216c9d84b7b81e60b245bd883f10c221545e08dd103ca2f8a5e0cbc103ca32ec6e983970df60ef430782bd1a160964393882713ea27e44b788ed282150de48588dd04ed2f065c78be117ca0e5c2f286fb0c120ef440d89e32466209c39382bd173d2dee0798b7b17820794a1b9427197550de5e081e516f60b24a1b94271ba150de5e081e516f60e7c86882c901e650dca1d93491af950ee1cf93110df602ac1a9815b28760af49a48d0aa8770ed412c8223287650fe14f871d0e4e4d246e9943d8c36398aa1dc8e911d625bc482940906b60caaa1bc1e5073e43442ff85f91b8219446be86fd057a0d4c0ad8d0b044650d6855915127ff020c1184bc196f60e7c86882c901e62e3c5f18bc1076a509c5f0860927fe17fc5ed86510dfa50ce272884b241d4ffe1cf82bd173e4c4437d80d117b613941ec83c317ca211c95b537d871e0b3c1a6820505f64ffc13f4b7b859203cc5bd53098d1e08625bdcb7b10c24c225bdd37d16f607845f0537d83ba079462d5309a6fa0af486883d9286a0ea41e1943303ba302c60e8c5d2612317aa19cb8f173e2f8c5f2930984b2088c307872726120a7a9bec2bd06ce0e141eb839b26fa50cca1a9437171e2e7c5bd8be3040a09640f0926d17c22f9430a94398fb620e2a1bd37d03ba07941ab8c5b1816317437d8613269244fc2fb815118ae194408e9062a8670d34a1954359782077461e5433859e) (ReplayFast.packedGroup 6 0x17ac5d887a7092e27a44b18b2517be13dc96a85730a31366665581e300c22f749ab84f70c1a32546cc85e9092620fc08880f3171e0e240be927b09e212bc2fc861325aa15cc429885d17ca4b74328881b19ee278c4f4847f2466258c6428517092a1c7424e84db01ee3fda9abccab03c601840be927b09e212bc2fc8b2517bd4b26076842909b1366603080f31956078c3808b8e9a6f0e8c05590d899ef2134a2c4cab82fa018493d84f1095e17e467b8d9501a2278465586370c7217342d184c70986016c9ea4cab82fa01845e684f1095e49ec2fc8cf71b2a03cc6558b251b32034486c83a31a6e2784088838510ba4b7437d8dc70b1a365a6e3c5eb0f4e207497889cc99ef05f403084f1095e49ec2fc934902fa018427884af10ba05f4030927b179a13c425785f901e632ac6e392dd107e367c30785ef2592278c9198967190a1c743938cf725aa03bc59284d90ae6168c6cc84151b2e057427b85509b8f05f403084f1095e214c64ac17d00c213c4257942724f52c9630885990c65273627b85790a31142e682881c89e307940f38bcc895f366c0f18be080c305f407981810a1649dc25783af03ce32ec1c480610f3a2c943ac93831a92325405580c9043e0d5410282c101f603dc685800b1ea6402c12c80e304ea13c4470895d11f6222c4e68302992b36fc6e385eb0f3a0e2464a8355040a37042ff81d1022204e49ab8303098a23ec37689e910394e0e3ce8389074604ec33a922f015603442e085c51b821c04a0389eb11c61f249fa8d0aa64316840df4b258f3a32ec1c48dd1164a02ac0688dc10dfa4c846a483a302762134a0389eb13de238c48f827f07a6080c18582db06a235f2990ccbb1ba237043ce86fd0712501c4f588e3040a09fa592ccbb1ba21e741c48dbf1b8e213437d881713d227bc47d891f0cea4ff46a44061895e079c65d92772706018459293211ba221341c486fb1b7e371c2f5881b13de247c4f488fb27f9507e3ed83c71b9b186c41c4b278fe60d1a592ccbb1ba203446e086fd01560e242f7884d103627ac471827f04061e541028d488f2b04ec188406183ce32ec3ca81e7015603446e080610e020e24a0389eb11c61f241608d0a8f930e24a04406183ce03446e080c9017a2c9c38080611b8e074c09e85fd074635242d585390a7613fc2a687c9081e00cc366808f036e020c102889b9eba44d412290e080c31c042f7838903ce2c9c5948b25075e1e9c3cf87a31a920e8c09d830f245e0c44166837105ba1704101803300c2023c0da81bf02b205bc2b98dcd0c1a13dca0f92c913c622dc4b389431216076c2a985510906120412c80e50d52226c326541f871220fc42294371ba6096441d87451a151e5665d8795192a3702990c6751a9132563808dbf1b8e0e2464a81cf074635243d38355040a501c4f489eb11f6238ca0f4c958712044409d8d490f4e0d54102940713cb279418147959b7e371c65d85ff03a204e409d82171a920d5410287a721ed12be93b93831956366c1cb84af1b2a17fc06881d11b7e044409c812d0276365c69b85e5192a1e54a2e8217040a002c3148625228a44c4990849715da27a41f589630a394c862f2881d13d2258c3f98d9728ca15cc2d093210a31519640188050f021b349dd84c4a8bb49dc6cd80d10bfe074464a85e51b7e365c09c8111072e367442586fb103627a44b1945d28c74f54947545d9b36179426283eb0a3a189490547958bca18249ab8aed103a278c3ca84c527c71a2c38993db8cc21eda3cacd9715de130c262847f0ba61734245870b128600cc3db84f7011e1e546cc80fd02de02042b84aed8dda1312257ccab072e1c04257421f8d26087a24ac5bd092a145a2afc3c90a131f6430c8838895f366c2f18609195649dc2af8aed1b3a139442592c90eee278c4f58943129e12a42578509015636fc6cb4aed85822bb29bec61702d616842b54dbf827a443a576caed19ed325609d813d26f92bb62f18aed2592501c6df8c950b8a0d9c91781d302764df66cb87a71a6d2bb64f588e304b22bb264ac83f108636fc6cf85cd27c52bb613d82770156081469b8675874632522afd27708fe157c6cb813d221e02ac2fe8d9b0bc6124c65585ab0cea367432884e510964b244f689eb122e238c256940907d633dc29b80ef0b96517233ac5e31b7e4b244f588e328120b0467b455f8b7a11fc6cd85e30c1232ac93b93830abe19d46df92c913c627a44f5896311c62bb46cc85750eee145428b84990f3a1e9c0888d3707460c4491782030b8209f49fa825919ed2bb691988b715de185c9fa8cf7077216843e38d9f190a209438e87b909b6135406f808101d2076c0ac856b0a0600cc09c81b88f8f21443ec8fd28ceb141c2408d9b0bc6124c3048aed15e232ac6ce865109ca212c9be92c90eee278c4f585752466238c4408d9927b6207c3ec9461006a33dc1dc82590ee6242c13b869d0f2219d43e353db9b3618246cf8865077a20948ee87b908162b6c34887fe8abf141c23f8d9b0bc6124c3048cab24ee125424e93db1b3a194442592c90eee278c4f585750a1e48cc4718d992812185c67b80ef28c2367c4328c852002421c78d90370e3a04b409d904f03b2137c2af90d2a8c31f64355545da41e136c3aa8864a7b7127424a847f0bc636fc964877713d615d44718d990c2e))) (q (ReplayFast.packedGroup 6 0x38b67178e2d0bb93b369198823064a242a764c3a303a53b062ba925e9d5f1ecc9d34ea38e9e1f5c41a4e9f8fb2200a74ec7d910693a6602d852f27a93a562ff931091331d24335474587921d1441b44b58fae226218cc31905390cce25a84b90bb90cc6199835f06613a3628882f9025514ce02d85329d1319bc7ab4e85a10a185c23486870ade44e42fd84fb11a13a0634384612112021c9dd89991ceb17ec243888c9cdb16744034e5783be3692729c0f509ad39363418e6c9c7b034c3894e15804e4c2a708c1e116f1176e21284748527015414945d78a7a175c2ed8e11095e37f2708c28d1c2a380402a878325be19422edc5db0ba2393426d86b513820abc013808328ee08ca702c0591c29380602e8e148baf14f42578e011c0a175c7444e059c0a38f47084e01895e385470080171ce91196257836d06f611943478e15051a016410c830f0ff638047268e529c03395c7088e0104863812729c5db08ca385400b85d11d99119625785db0ba237f47268e531c0a38f42328e109ca712bc6fe8e4d0bb6174472984651d11394e2578dfd1c9a176c2e885d708cb397423284d69bfb394c6fe8e010476381273dc0ef01f939d64e085d10bb6393426d4e699cd23a0470847cb8f964f4a72bce751d09394e72b82470482394a72bce7b047a395a744ceaf0496395a2ebc24d0bad39a67448e8d047a39a2744c2450496394a742ceaf048a39ea740d4811c0139d612682411d1938f6124824d1bf9175e70882471cd112be78984af1c7a01842eb81fd00f251c472e8e750d7e3a0273ac5d72096176c2e891231cea137a740ce8104923b040054e819d923baa73ac079203539c60b881b89cbb1e0c35a94748baf38f403084af1e2617441ba9245256a1a0c3c18eef10ee51d4358883d0bae3a0474a8e9d1cba3a2421c8e849cbb394c1b6837506f61ff43fd83d91d3e0c3474c83d110420bd46a145d786ea174478984af248a4ad43418e3d10ee1e0ca3a86b1107a0dec1a18eef00c2176c1b685c90bae08ec72e8e711cea0c8474894830ffa0f6473b83d1104235da748c439001538f62578f131c7a491495a84691d2138f6a3c904b28a512be2ed85d1095e412c71e8ea300c21354a3cc3e5012e2c72751c07903fa51c480d8ea29d4f0ab426f4e3da096176c2e889799142136a257c4af01f238f2257cf13248a3abc34185d10b923a9c43b8979085e024423882c30c6612ba753c0df28f125e607d868310ee25e423792de9d473abc75384351d450a4e3478293043512be0e084af290f521c0ef81e714e1521e52981e1161d52160f281e3161d520e7898e64a56b39a411d8e8ca48b491412482431ca5491672b823f1cf53b6e07c84d69d933b2476d501ba096176c2e892b5055a136a789c04f1c293c1607c84da9df71e0c34187149ddf1e0c341888e9d67070c0e286630cca00ca748c0f913a939b636a8e338cb21c4a70ac28d248914f629e8eee963b070c0e281fd010e00ca29eceb313aa14f471980fb1c2a3acc58e8e6d0bb6174411e8e91010e3b364e084da9d6714f407b8e329c87037c26b4b1d8a7a38cc14580550bb607042e481c501ba1b5c260453d8a7a390c58e8e4d1d212c7658e8eb31c293936156807f1382520a58ec53d01f2390a29ec53d0bb6172405584c7290a38542e880df09ae522476684a3085e11a42338f051df6406c26e453d8bb6172405584c7290a38542e880df09ae522476684a300f60f9426d94871d22070c1b6837b0bae071458e8033009a013c7268e6d047e3c1443b86851e260c4c29e82f90a26353a58ec657163a21dc2238f04a91301ec028947108c6195c2075487a90a385406f85db0ba2412c26d5485a90a037c2ed85d109b6037c2ed85d1055e51ec26b54859d223ace1208eb2a907176c2e8947b09a949ae362926b09b9520611f8dfca8ff08fc00553b58be60e6440d44af838607140308097013612bc01940a181421a9403793b4895f07042578a4f13fe07bc53644af895e51f60ee8a12895f07a4257547b810e4ad2a3cc5db0ba2136a95dc6830d5e4aeaa3bc6e106ea0dec34188d30faa0d12a3ac6830da93b0621d84471d8151ce1f284d49b8f04746e35471838607141f1805100653b262188ec8a8df199438c546d945a0774538546b8d061b843ba8712a8d307ec01954678eea1c42a32c68312a61b52a2eccb303c2302210fc059043d51663308718a8a7176c2e884d4a76701bc9d953fd87c60f9423c538383be2c2a9bfc19f011937164108dc4a6af1abc35984d4a5bb196438c527b8df2327286cc7ad061d15662ac8344831307f40c44d998caa086a439c54510e64dfa655c7050e1619aa373c68d0d1614d2235c80f0dce17720a5c14b08d5087e184821e992b0f8c1f384c097bf1a4478c93bb17bb035c0eb427f8ba617342b5427984fe0d7413c4b8f8b2e514a4e9c61713a6137a514d1c71f4610dc8f344af83ce28a20bec449088e3ed2079d1cb1f2611548eb406182fa018493d84f1095e17e42c6806102fa49ec27884af0bf24d240308cab03c605f493d8bdf09e212bc4f080d117b603cc5c7838917ba17e491783a317621e9ca0389ef123e27ac471870101560ebc41f885d0ca24b541e9827f0ff20bcc8414bdf9956078c0308bdd02fa49ec27884af0bf2044464a883f1b322f6c06890d90746) (q (ReplayFast.packedGroup 6 0x56ae440876aab534cdc40b55a78c3220f29cdd39b0655569618595930435545e2d99516ab471f0c41455a185b61ec43d6822e8f9f203c3e747538e9a1d4c335559f80a6015418852a38bf64a8a5eec5ff07462f72acec2210681566e0fd820106194d3626d84d9091a4d32acccb37167600caacbc60b0f8648342bc84f702be0f3aacac1c124c217fc59d5035ab2640d418555138f3a544aa1cc3c72871564e1858693061d56461d18145062201540e7558f98be00caac6c39704f6562e99b881cab1321146f15587861a0e0c101825704ed56162f786f91039560e186868f298556069b38371276116f62de84a89d9b08841a1470d8d1e49a2114c3bb11ce3b32113c229044e1c32a7dd4fb04e921661e18858aaff096413a523d8b2a48f2a7dc11129f555f606f9572aaf7186c41d87490e9e52faabcc5b30da62022a8ed51d0fd155de1dd8727054555d62fd84c0aae751ec26c4f6d87660eec6c84f658786542a18cc8b9117a23c447683189ea33d947a882491ed955c6aad8fd5068955be2ea85c70a6d216642c950aaadb06fc0da85a102fd55ae4d689a4a7cb05b49f255698236273235cc6b90ead559e63c87271849559621184d88f9714043e987ad0f95558e3839561a96a19aaaafc755056d15b62d0856caabb10d47ca555b85b60d02aacc3a1028a03540e7555793c65556919920c89bf17042e284deaaa701dc0bb5551884254b630b84d49e4f54b47b94f258446363a791cf231e4a0924793554f9d7e3c3c1248e789133186c7518899107555364088f82aa971684a985549a2b23dcc12390e6aa8f0b6c3ed8342aa8b16840de554387860f62aa0d3950d7a20daa9fc079125554f6286918eaa7734541118d82aa73182c80d553786b228b292fc57924bd526e2fe949aaa6b1d0ca73552fa72a54ba9bdc5ef094a206a3e0c7bd0f82264c9bd49d38106274aa99c5ff125d54c635e85630462020c2b6552f8ac6360426c552d9ec608fc7da552b90a2542aa94c15f0f860cc2a93c84d297954961ac8351178d548e16e8105061554861c68818aa3f1f9c41e551d8b422022a82c71d2a09546e30b899aaa331ecc0a18310a8f30e84a3c830aaa2f1b4c23d426984d252d2375c48d0e921baaa8ac42108e94f9e3dc93e6aa27080c18655118f721aaaa87c373052954363dc8fd2aa171d0ca71550982b206d2a83c61b2751541606f93a8a93b17eca4e550388421362a80c9eb245553fe1f684aca9fb16cc0dd54fb84060c42a7cc20129654f5e2e093d6a9ef01fc95c54f58b424efe1a3947b277d53ce4078265070553c61d082130f620c32a77c71d09b53b36766829ea9db1b4ca5c54eb907e1f6c6e641d78df6096413b40db81b6075aa74c2130f620c42a73c851268553962bb925ea9c7186c41d54e18b2e13ec9a554df8be6206aa6ed23510351cbe38e872ea9b7167c0de54d98da21ec440254d7842204fc18854d5a2da430c18f919e97bb05145ee54d3907e500aa68c20306154e5e6c09396a89b513448c5275a4ea1c0a70ac133028a00ca469c3c705b61b4c428929726861f6ca578807112e1cdc39e8343068a16cc70a88d3006205e2a50c5fb29411d062ce8740a99f1ae4a66c08325712fde0b28bf6a9970de41b5830ca993195c32a837906d6099c187830d00b2531e09780329b172f1c0ae8d8aa98b17ac40e47cb85be1e6a031c7cb00c5530e186830f2983016410d54bf95362a7c33554bd96ba2d8433554bb8df6331294bc2df0f5a4a5aa5cc5b3100952de2f785f318c91cd63ec8734a96b123437554b385ba00caa58c35115cd52be3d88800a4af0e8492b926505be19aaa44d4890a695266369878883af17fc0eb47e58fca5262a56c055112552ae1d683ab19e526de1f183e508e5256e4ad89b6862751e418954a987064994132866aa8e70f9ca39547fa8fe45a2a53c0570825529603c8230a94748c463c54a187fe1302a4fc3ff0b5214eaa4ec0ab125d526e0a481d68ea31d4433554998fc619aaa4bc7430f1152563ed8fd2a927214493f549184ca2652a47c7db0d5552363ce853aa917238c3e4499780aa265a4c2c3a3130952262e984c0a8831be4a205483828614ea39dc7d50e75520636b821b009e11f2117c66b28a608bc1a1547986f20a52a3bc305052951c63cf9384a8a71f543ef866a8e731ce439f866aa79f0e8c917526d8c2e136a3a0c4210ad91cee39d87410cd53a361dd92b68b6f0e649364045808a3a3224ac5b709294c2e3d9930a97bf1a445ef501b87764f3a760c48720353a263028ec09d031a6c7444b1d963a3a0266fc3c719bd371e1c98dc6a6fb140c9be4b8f89f62e3a9b3c3a326cd0b660fc82d8913b07e444e487183f221c2487c3df121d24361ef890c890b0f7c24248f587be23d295ac60f256948361db920ca80f184c9d453d38c26219a751c61b1d454e9e2fb892e938f01244e344978bd6125a323c6b30c8d4e26226938880c7011c0314fc780ee3f1a915c397280d445e1d29116930b17f4915407180e226129b0c39f03a514ce3488532963b0f9458e46d780ba1b5a89cc46f2271266e043899aa1b7017486d530b85b6052418752b5877a2092906c60b241949163ea87df1955448e30a83c710712f7e20585ff17bd422635d855d0859406e9b084c29eaf033c33a4eeb81a236fa717c7db0689) (ReplayFast.packedGroup 6 0x2e9aa23cc791e4a335c6948d8f072209641a68b83859e23ca178c2f111fb35946b38c35077a0b0c15e8c9b19ce16fe3938395288d0bc61df82f1170643441b48385073a0af42df88fd18f6304c61283bd0c1e576a47ec8fd19b234ac10282590be61bec1dc94df83ae59a447182ed13d6587247ec60f077a23f4646884124b6278c45b92332222209cb0180df0e3a55cc1a148fdabb617ccadc901b13ea22b491a849713a25104a6f8ccb05ee331437688fcabb71c9c10295db2976567400587690ece406c89d89f513f2588447682ed2bd21fb48a255db84b209dca1b896f2c45567636b93092b1f4d0426245bf9bee31e4b1a8cd71a520ef430782590be60baca7a80ab016a02b46f085bf0dae4c2426245bf9be2002c27789550b7e527602580fc8b7f09645b08b5d01be03b407480f9262a37ac27b85bf121a1b7437a82a32193432413b45bf922216fc45c88e9122a076c0ac959ca62b16ac0a081be97070bc44c382c3057a0d5c5ff96731705261e1ab8bfc860707745ca42f1877e0b0c15e967121a20e141b58303130e34ac63d8cd90772096410285f30df6075ca1b88e511c6220c4f5961d0f3a1e9c1788ded039616ac05580b51012200c6f1910b0fbe121c87992d128e9261e1df82c3057a59c4868838506d60c0c420966d0c1e261c87d95db222607248334987840a32342f9931520361bb4a5d89f5115a48d440c849705f2332c47ed49d03950c0e6fb8c79077a183cb1a88fd060643ec889906691fb2d845ae8111024637ac2d581b9037e05a40b680f901f60254ac74303ac6a0c0c80c9309222641944089062860717cc66b8d2904b237dc181965d21ea072c9b995bd015602d48798de1102224bc87b84c50bf6592a181ccd704b22d7c5ad8b5d0e3a1ca4410872b21f21f7cb3a90f3297620444ca8303130e23f426288e318b559d6376865104ee50dc24988e105a6002c47d84ef060625543d29384ace359c463d81dd17fd59c616196712cea59b6b368c12aceb59c415e82c303ba59ce5ca8ba7040a09642db567198f207745fe566f8dfa02d413c566d840a59ae42086fb2c6559a61c885f30df6242ca1b89e305ea5872b33c25907220ecc1678365016e24140ec832eaccb406cb31d2672881598662081dd178d597e933881aacbb0eec45588ad2c46242ab2dc2cf2c41596638e8834845b05b41168346a5334d0488981ce86730ce494c4d8b8d061a2c4004bf797ee362a5c7c5fd171d595e2fe9310acab1d8490355edabda329a5fbc15b17ed3c967928d28aca717f429b565181aa593e09c81ceac9b1be46e350158f4e048c79f4f239e46093480a5025a01640941258f22ac971a443db44af895e0a52b24c15903b5591e8d6939522a1591611894a5010606d2b21c5b300c148b60e787a7022248b2b20c351188158b62ff81392c59491e923920cac7f0e341a584972c7b4954974563b892e13dc9e656398f664b3ab1bc34d054b088c42082a5272a456208fc165023d4c5642082a52b7a46ca175d31505d6072a06dc3a501b5568e1db95a2ac6b081466b5633a366407698490fa84df0e3c13782f505d24072af0c38f12de23e4af08278ac630964928562f870e0bfab16c0d703a158ae1c6881aac5312846e156278fa614042b347978d761e5ab12c11d1399588e4fa88e910521ee4af4562184b20e3c478561f8f4e361ab0ec393103950161ad82cf280a360ab0dc0190052054ab0cd235102e585e4b788f105de09daaded2690dc257fa766c8b9117a23c447682cd1d9a0a72a5dd5bd0df252eaaded5bd19ad58563478710ac27031c14a560b878e186cb058749107956761b182cd2b3a0a72afdc7d92bf558463ed883ca9d70f1ca75560f90aa4342b06c3b323b5582e30d866b0fca1d3c41e536f8fce4dba17ec2cf05f914b62e0852ca6270edc9898334ac131e9c2f5811d2459568e30595a2ac0f108423d55ef822257bab02c3932881580e3dc87e1104a182c69156018b421f8440355e986c60b34af455ff8c9e1d5aafec2e1068957ee2ca936c8f331e641b255f98c1a37caa8fc3c72a3d57de359866aabeb0da41a24fdb89ee145a175c2f305d63f6c13a5315871e4c527b6cf6d19e60edc69555f3878e1f6caf8c855107157be3ce923c9b9b0f1c3ed88551b9957b612c8cf2abd70b3c6b95315915622c448588e3262957a61a18221053d4c561b182e904e9047e1db87c3262a4832089c113023e21e2af3c79d1001015602a95e58d120872af1c2e320231eac8084235854e08d21b0cd651082359a152c8410e4e46d2150c2a506c20a82a7ac7e102e253d24c3d0db130e43da80ac247202950660919418abc3204417e55df8f5e20229fcc5f302464fe2aeecd3f108a359aaedcfe9268243eaaecc6b10fd1575e12591aa8557017415555d5abaa34cc1ab8bc6abab0d4c1a68bb8aba702ac26255d1aba234cc1aa8d72aba30d341a88d3eab9f1ebc33555cd8b9a130a3a8c38904ed1d2e3a58750ab97005c0a755c9861e016418655c787465702ae2c5b308f9570ead2804f0615570609d90350ce944a6256912928055496a928d7306a62f52adfc2431ee556f63808de0a5b71e7496d55bb8d121a1418855b999b2210466b55b7996656d64228cd8a5030ffc94055b38d161c4aad8cb0f108a2da2ad7cb0b108a2d92ad6c26718bd))))) (q (q (q (ReplayFast.packedGroup 6 0xb0426c947b01fa1e1c16480212c0e03f4296861d1c220e8c4c280c9279e58cc099959b09b201848b785870b02466451090e2a2df45bc030519983ce592a8b7d16f23323dec2249186ab3713643fc85b52b36438ab53c68708c24eeab03c0d11c2156e67c584471f5151a61868f19061536661cb8818842b136c24780dc80431dfc3c382c1058e008407680e9042a06fc09f812f031206fc097813f1b31085601080f70cea0b1c16087870f0a217c41f85b3042a24bc26293190dae51ec7a842158ae6531c03084e12b71008616382c10f0e1e1442f84d90a5a51ec01096a70a5a3f44757925309b25aa416e96072cba0854af090e2842b1f2c00e94690c2e13641f2801d00be08549a656a989b251ec0df81bd027e02147a886d7043611f4b4140218a5a0b0426c947b058e1e1c3c287f900425a9ea0086d71ea10086296925309b251ec07e959f01ba0084b51864f04363d42af0c1e72bc15a96108805ead4716cc2d0842caac3008400b80dca8d313641f286170f960b749a690e30f62567a6cccf511b3206fc7a8813f28d152061f28423290211f4ab0853306150b7609782dcad431a44209569f81064cb2b4ec1592d3704440da50e387ca49b421490e2ad330f2c1c156978b9e176426d56958c2e15a2b49c08508595a4635f866aaac30804ab0568f80ae103ab46d26d085955861bc82df2ac15a2e4e58566ad133dd421a8f76a323462421b9190a2df45bc7d482431ed545be126824122dd0c4e189840caac719ac1329562ad0f206c91a83b12d0b246c1e9566dacd63e2cb368fa8ad07193c21656818ba6171429c567f86e20d9c186567d827606fab3dc5a908f559e62d9847aaccf01fcb3356778b9e176426a549b8746526ab3ac44f238959ce80b828b098959c670a922eacd759ac8e6843723d959b621a8f96acd7110c22791bcacd31a3c38c42dd8a060b72b33cd811faa0fe2b30c1712ab559762a6840b10da1a4418846858d0a1a241865633ac6610329dcc3b727720cd2b25d64b17a215f46d5564b8b0615d45e956478bce178c2f08c608627017418956338746051402b81ceac63053cad254598ca65162b0fc3a329f20c3c18681fb1c29580e11c8566abdb0334019546f85b60f1c1a0508d8cae51ba461c68f21190b7616e88c2a5bb193c96e495b92b613b29cbc07f272d52a61d094a8abc3078452755db82d206d2ae7c367107956e630481e703c21ddc60455aba3ca47fc2218fa0a72f186c9cb8fd5078e20f2a63c1e703c231229ced39d09a938460f381e51c21437e346840a9eb70134a63809c80bf04fc02f473390160b6c3994f519eb655ec86f823f04963d42abdcf5b049a090c7a850df9ea6091486a4f5b9eb6437c11d82471ea1437e8a7823d1ef93d6e87890df04823d6a895d12b2af608fc1258f6aaaf73d6412290dca25744ac7d4823d22dd0c4e1d0805700b60c4aab3c2dd025e043aa6fc4e10eed52ce1d181c1285b4994a5983829d2b034474a54058e0256329a3d235280543e61d5832c9edb0ecc9a34f258c0a153a731cb8d28062f3a571c5fd222d26ee011801702a9241e306816503b51eae3d595ce9207121c06992aa8ea7136c2ee84fd0ea513ae1d6860f09d51db687a882121f113ae424838704b2406c4fa89fd12de588448f875105d20f4a178c36710710a9615282f11aca0b0c64d84eb06c230d2275d27f19ce186c731871d078620e4a1c8d330a120ee4111944711ce26ec47788bf11d62414474896f04b20e545638acb0f72186c6af81650c1a0cc419a81db05aa037c07080e30df6263c0eb80ab008202d4124886f1aa21db44ab933d09d603f4217834885e30a94178836187865052178c2c3054a49fc30d8e630e920f0c178836110721c74966890707b20e14481834d188257b46798ca70be60ee410286fb29bd240e93f861b10721ee42848ae3184a33cc6468d23059e0ed410286fb02ca0cbcb19890311f257840e482fa95c70ee493f95410c3620e457182cf0446494495e915904b223dc609957b2832332c2d587af1012455434188112c8d2b8e5738ae31882329c25a85f3040a1bec0eb88e313d658743ce961f0b562024885868321e5241e48395b91849241e3dc95d52cc20ee41c9890724a209646094907acce0c0a1b0c2a524fe34a430d8e6307720f0c41c87b90e3a0bc46c78f25069a0b3c9a3890711da511c1618cd685e3507c152c2f1073e0a946b382bd077a183c86882c319ce34cc6b28d671936559c47689f906c2406a47ed5ab13f10a9617882a51bee0af469583b9285a0b0c6958d91059e3364102838f04b2576a152c2c32c0623f417882bd1eda0e7c94c82bd2816183cb2582a5069a57b46538d83040a0e3c37e8277286e238c17689eb28090a961529630ac9732341028c8d1a2a1bf43288841228158c6af68ca71b0608141c786fd04ee237491996239082406ab01d42d05e123f6178940b057a0ef4694942d1b1e0b3c161963519ae0e3c12c94bb286d0bc617888fcaacf1c9c6a6544784b20a7a178c2f105860af47b694472ace31ec66c8d2b1b220e441028259059e576e37d9436aacf0bc416182bd1eda576c6208c13184a559c1c79630abb70bc416182bd288e576c6798c8d069a0814b358c8cabb70bc416182bd2bb6511a95ec8e712024af2aedcf6d0b7e58dc65355b983ba) (q (ReplayFast.packedGroup 6 0xfb46d38355108a4694b6085772d8d5b263d38fad231a15dc1aa834d1b6a1f846ba56c59ab60fb46a95635ac6a3592b60cde507da37bab5ecd8907da361287ec36706d206844cd83409f9f3dd42868f829ed317d429a41a984763da201dc6870d061b3434486d10fda1ac43fa87f1007606a47e7850721fa5b0431c96c52d7a161484856bdad765af411d917300f20af495c56c58586023c15e80fb1faa1314a5d85812d7647f6b5e823b22e5460e90e91452372478c2bb823b07da10cc6ee9183179647f2b60c7f10fea1fb436886890d9a1a0c343803b03523f3c87e82c3197a1c04b598dc29f2315d44218dce97c32f844088f912212091c8c650fdad7e0b0c87e863929761604b6050fd85865afc283863124de374466b8585212206f4b5681a11aca43f410296c2a4df16040304fcf835200ec34386830d9a1a2436887ed0fea1fc47e782c324de54eca05863118de07846f5526f8586522493796ab297549bea4482c32d7e49bc42196c50e02370c6f2857b2d8f1f646ee56c5997a336c2bd87d919a549beb5f82c3057a522493796c19b861c0465e5629aaea1114b144be197c23e4a6e7cdd50fb2373a87ec44d0882461412390fcaa9b5b04b61823b2a9a3e12b61cf6310223d82b60d6c1102255247c9899b08663e7ab60cf911ee210cc4cd8f9cad531f6c6bf4fcf835200ec34386830d9a1a2436886570caa1fb43fa87f11f9e5aa4b6086391bd53f3e0d4803b0d0e1a0c36686890da2195c32a87ed0fea1fc4b5496c11b922fcc2c396bb06a60d5c6c48d5b05b63f3ab60c53b009a027401180fb2d5a0534b5bc39f2cad5aa604782c301f203ec262953b0a760504aea80a906e60dac1ec55d58ba6171429a553b999a1c046ec41a980761a1c34186cd0d121b443f687f50fe206a27eccd690f4e37ba5edd201241614348e44623abaa44f20d4c2c303525ab431196a917b63f64a9d8be3225a44142268f5c97b7352c5dd808b17b63eaaa9dcfd9040a2e5a7eccbdb06ae468a311d6ad057a0b0c07c80fb0c723f6431189872a760d5c5f68b9717c60814270800aaa77354c6a58bbb09c2161c9004987930e3592311d1a32316188c8d94fd98c725ab40478fd51f363f6496296b72346188e8cd8fe70c46128c6f04fd9a25a44147ec800b0096438425186270fc254eab5bd5d504760bd48b891690c4635920d4c1a92d665aa60de89cb2407480c7ae8f7f04763dba901d203048e09048705203a1e608f48a841a9a91218c4b5b81a921212f6e0d28bda8353131407d81a917b7069c7bf41a983522f6a848cbf317fa16045f14bdba1e6462c8d791b3233601242268623034a424201dc6870d061a2436887ed0fe2480c5ed96a900765acc0ca56a997b6480c34386830d9a1a24368866d0fda1fd43f886fb092618c4b5682a5109601842739212a91317eca4456378bf614d27dfc8110eba3e0c7b08fbf04760abc7b8526fad5211345f0d10d048e463a5edd2030d0e1b3434486d10fda1fd43f88bdb0df21bec5f0963724dd5aa67c98f631f0a10cc11d8f9f28f63dcab1bd6ab0586330465c8585172149be37d86f924de0b0c65c8587172149be16194ba97c3510c5f052138016472c9098ca50092143493783fc994b002c90982f5233d2f8637d86f92d5a0b0c15e94bb1972325c643857b19861f843ec8ca52c6e33225edd2030d0e1a0c36686890da21fb43fa87f1007606545f08bdaabab46bc11d917ca58b462c11d915e97c3023c31c96ad057a3f545f08f9ba366450411d918097c3212c1524bdb8076065431c82c301f203ec7cd8be1241e40048d991dd094611140d38bda97c3212c4208be1258a378c6e984e3034e466a962c3c30fb61f641ec8bf702f60e6caea90aa97c32f845f58b95258a5aa41e193b117713e6e8a090f30096212c0d387d9258900ee01d9141220a43cc89e884b089a00f40d490908077091c11e803b231646bc8d99151089a212c4e59091032642aa0cacfbd1f723e3c7ae8f7f1096012411d8f6f13963d240ca909108663e6cb5ccbcb133542462869090a4071a0c34487ed0fea1fc4b5c92032d7f5aecb5e82471f555af6898881122655aee8d38811234945ce8ba881122e55ae634186890fda1fd43f8912d23465abc11d8fab2d7245c2901d2032266469c11d91752d7301e415e8fd4ad6f5abcb5acfab2d6703ec262520390221da490156b1a266091c8d356afa25a091c8d155cb8046572a8e8d2190a1a47727d6d1d123aa20448e74fab9f563ebc4088facad5b59fc9d856ab8bea5aaa318c5f726ea18c2b55c5350b9618d2b54c6fd09c6482c17a919aa237446c219910c8033006400b809926294b3e16d92cead1b0814005531784b24c5c80d5671892e1e9c68255ad80fe4ab2a5bc3bd03b54096b4684d89e473c8c8124907876a241a985c5e5296d1d361d1930a81e303c4ad642698e9a09a2888c60f222149461d9925099ef0e3467b560780fa4cb2687c0851a1d566eacd8d970b062f32acdc5870b022f42a40c3b719d900861638020a73b07840f28a0280431dfc01050e38ab65a4a010c2c10f0e0b2401090e301da03a407b8e110746073c9888145026617040c494731c2a46660fd8f50a2df185c9ce50e385921e1c3c2802109b214b407e83e521c6109470883a3017a032406896712c3e195c3fc9480a1c7) (ReplayFast.packedGroup 6 0x7bc0f687f10fea1fb436886890d9a1a0c343803b065a3eb4104814b06b2150c2c5857b09362fccb558bfc89371fc43fa87ed0d061a1c36886890d9a00ec1968fad03da08240f7814b06b20d442a1858b0af654646c48deb09361f6c16d8def29e22114a9d91dc8b1737a4a8c8bf88a8715dc5fc879503be31d20a5c14b0aee36d2104c7f10fea1fb434486cd0d0e00ec368868303da07bc1968fad0fc208240a585810c7236e2104c35104121e540ef8c4288bb2f8488282471f1d0cb60f786890fda07b4a6583110fe21fd436886cd0d061a1c32b8655065a0fb422e8433089a160428685431f3a3ee47b0954d04761f849e48f708a87150c03c807b22ca08ec88c45439eb64f8406086391bc1117619681ef03da1fc43fa87ed0da21a2436686830d0e00ec358858b17c618c401d87f10fea1ac43f686d10d121b34341868703da07bc196858b17c60fb46d383110ca61b04652845d0fb236f44218db90bee485a22ec1110f7236d43f4845d0a8636e222ec4f70bd63c944b4896d12c224fc28c862910225abc22e4ca583da1fb4344831100761fc43fa86b10da21b34341868703de0cb42c58be31aea0d4c5eb83ed1b4e10dc7d581ad093636e44218dbd0fb236d493f8d010d7a088c0b290a097c70fb46d387e10fb60b6c6de830d21fa2f8c42196c88b17141c2c587e10fb60b6c18690fd17c6213c42292c327a65b025f1d1f1124310c4902458b86a2141cb5e858b0c6348748e891332d7e08eca9f91728b17213c42293ab1b26150e2fb9390863f47c40d093c9218e0c7c8ba449b8d0e1a0c3fa87f10c610cb6196844508661fc43fa87ed0da21a2436686830d0e00ec0f681ef02960d4424d8d892a32082224dc7f10fea1fb436886890d9a1a0c343803b03da07bc0a583590fc21f6c16d830d21fa47ac4228def2a323002196c7f10fea1fb436886890d9a1a0c343803b03da07bc0a5838d062204443dc832d0f2a546463785f306a236243f087db05b637a46f794f1108a182c666911b24324edc13983fb93ea22b40e5432d8fe21fd43f686d10d121b343418687007607b40f7814b06a208243f087db05b653c41ac8c01172e211488d921904e65afc07d8ffa84130d645e4414bacfe36bca8c814b17ae022c1a98d750fc236d42bf8fab013a01dc03c955a83df08243f887ed0d061a1c3fa86d10d121b3401d96cd2d7607b43dc8d9d03de372415f8f91108a37446e78dd52d525aec2bc8be30f2a31741d582bf108a375430a84f70bd60e3418881110a1a46bc19688671b850cb6380849b094e32f40e594f111560b3448089430a860cba15fd53d237108263f687f10d0e1fd434196bb04125b4cb63420985fe463a0f7c7f50d0e07b40a587ed0d120c440a495190fe21a0c36886cd2d7607bc8c68209086611348ca90951f0507be3fa868703da052c3f6868906220524a8c87f10d061b4436696bb2d9e07bcb69820883df07bc104cbe303d231720f7c433089a465c84a8f8483db1fc43fa87ed0d9a1a1c01d81ef1a820afc0f6832d041107b629d8359177604f461b81ed2d563592196c7f50fda1a1c36686d103de352c3f886832d765b3cb6982ff888a467a15fc6cd03de00ec6a087f10fea1fb436886890d061a1c6ad82bf05fe5aec28696ce85ff356c6a583511a6a1f843ed8d611fb215dc4228fad2d625ad4b6242bf8d9a1b440f78d4b007635043f887f50fda08241a88d350fc21f6c6b091931ad1082636686d103de352c34387ed0fea5b1a0f7c7f10fea1fb436886890d9a1a0c343803b0cda1ee41c98ca51b3a0d54b5d81ef1b921e9c8c690f72372143c4228dd51b9e1f6c3ec8d7f07560b3c17f88f7120224841968547047a46548428fce83df0d54b5d83930f72141c29d811103de463487b91b90412213c42283fb1baa373c49487db252a35fc2c782cf02be0bfc15f892083df141c1aa96bb2daa58a440890fb04124bb44949295230616240f7858aa30714ec8c1857d17c604f40f68c5cac530d548d9884f23075aac6e84ca58fe21fd43f686890d9a1a0c343803b23063294b1496d52d965b441a682f51aea44b43f096d6ada35b44b5d56cb8fe21a2434186870fea1fb4b6a88112db25aec22296caadb31fc43fa87ed0d9a00ec1a682f51aea1f8488d56d5ad9e0bd48868811220958a6b63834d1aea1f843ed8db51b7a5b5490e88432c515b5e6da96d58af658a6b558db8994b1fd43f6868706aa5b1c3f887f50fda1a0c36886890d9a1a1c1aa96bb2baa5b4c8c791b32c523292b69c7f10fea1fb434186872d7620448c596d1888a466a88dc6870d061a24899910d2236450422690852d85464e2bb88452439460e8c187f10fea1fb436686830d0e00ec8c98daf0f4e5b441a68d750fc21f6c6da8dbd0aee487442186311b715b46b5d85812d934f4c6dc51938fe21fd43f686cd0d061a1c01d96c923060d54b5d844508661134b6896cb2366464c7bf8845210a1f647ec56d18fe21fd43f686cd007646e48ca8f83109e42143ec93d325855b26b648daf06aa5b36b67918ca3071fc43fa87ed0d121b3434186870076460c6d783552d8e5aecb6696cfa31e20448c556bbad76468ab66c7f50fda1a0c34396c70fe21b342228433089a5b2c8d991931efe211484287d92d815b2e408919ead8f46948c684452339460e3d391832d92))) (q (ReplayFast.packedGroup 6 0x7c01d86b1085e1b543fa87f1011a011484287d30ac21ce407c934c808b019402240378fe21fd401b806b011b02347c98faf088a3e9a046c08d08a611348e5408da3aa1124902406b8fe21fd4001803700d602347d78f0323e22c741209174811b10bc3f887f5006e01ac046845300061fc48f58ef7163a09048b6408d80764eec20785fb00061fc470f8f9f163a3dcc777892f029601ce11d8f6280d701ac21c84411f4d01ae7d78039887a481201bc7f50fe200dc01c806580ca24848ea4065882a10e4035404981a2131201cc0fb006e1fd43f88039008b470c8f8844500d500e601d86b1085e1b54163803b210a1f843e9803700061fd43f890970d6254fc21790850ac206841f28eef10ee03e4262934d085e3e6c01c831f29aa126c222823b22c500e656e8701150100de07d842f0076103c9dd85fb0d621b543c1892e80071fd43f891a71d7e3af40248003006e3e1474291970872467a01bc453233d000e02487ed0fe246e43fa91a700761ac40018f8508de067c01b90b100ee44e4249846f00a21b5404e87590302467c312858f09e6255c4ba40378fe23afc0248ebd00063e14742919700761fd48d387ed237211bc0cf9139092601441f186b10a8e1b543ac803700f245640ca893312ae13b48cf4037813a060407f86ad0d4a45648da81fd2a7e1cec7ea40038fea1fc48d380732162064c03280031fd200dc04687f50fe2469c03990b10072465c2a380650c81000e3fa87f1234e01cc8588039232e151c0328193009204048148419126624d449c935926a2222c0468003000a03940b38045052e0c5c35e915882031fc4024804511424562022c23d029643ea01cc7f11d7e01243fa87ed011201cc8d390b1032611840f98b1d22b2467c3f887f50d621fb401d804900e6118404491a72162064c0f984cd0072124c9dd8ebd1d7e011425e84b7236614bc2b0842d0102133c81491b50d4e1d7c36c829b12b61cc2022c049007611843f887f50fda022403991a72162064c0f993bb0d62133401c85230bf6019475e8ebf1fd224bc01b8333011a1584443842d2796020426790290de646d201cc089234e42c40c981f3277617ec8dc819f00ca0f8c75e81bb20ce1044b40923d143200e408085cb085a02343cb808111123f4444f86e10256011448182e721b643ea0f9d1b900b6017418881bb20ce43ec17c8bb0833f141c28893bb00b6419a039c0490fe201cc8cb8461034101ce02487ed0fe246e43fa91a70076272c8ac80730a0e1444833805b0826124c8cf91a70c4a18f2039c7f11396456403988a312e101ce3f887f500e6469a0a5c28b0dad01ce0d2858f0c4a467a02ac037011901263f8918f0fea469c3f691b900923e149c4892d111600f40a580552162064c032808c80cf0a2ca5640558fe2463c3fa91a70fda46e40248f85271224b4445892325c200f40a5803b0d6201cc23a86d307ca02144e5915900ce01548da84d3011a08f40cf90fb20ce07ec02c8105043600cc145828118bd0156033918f234e46e49c4892d111624a4980803d0cf60afc75e871d047a43ec0fd805505ce1ea43c5866b26fe419c7028059060e0c14a5a821b06e653ca02ad19f234e0afc8c795e52216015402c828d1fd2131429d91b309461d7c6ec40738342465c4e5807322b101260a587f10fda1fd48d382bf231e46e48cf867b03e6150484291970a8e42c44e59159041e0124498420fa10a01cc8cb41f383e618942c441f38cf625cc024d27907ea4bb425084a3009246cc7f4829321f50656356930282971fc48c787f505fe469a035d1cb086647aa01dc1ed02961a1c34186890da21fb435887f50fe21e5401d845d00d6113421981952a9a5b0c3f0823b03e655247cf8087125507ce4088fbf2a623dc2035d6bf2d5e3eaa01dc79503da052c01d86870d061b3434487ed0d621fd43f8806b03e6107ca9f87db041d107e8fe83fda25a08ec8b8420f9f5a2134420884b25864f4c6d483ed2d5636c20f9c7f10fea1fb4341868700d63eb41ed879502961a2433686b12266487490c81f30476012417a86f90dde1bec8b9820f209654fc46488cb24361f8494d908507fa47c43cf86a5132501ae3ca814b0d0e1a0c344866d0fda1ac43f885430aba1bec31191e3221a5b5411d9163114203ec82589cb2a7e40b47f891e121721f840358041210a083c8e188c90a8e1a94970841e8c47052c2ae86fb0df2150c0f686870d1219b43f687f1088a484a2aec54303da1a1c34186890d621fc48ee8f9b086601e449591f90fc242122a1c795029600ec34386830d121fb43588841109a150c2ae9105258a272c03c892b216e1f843ed8db7210a151c8e0455d90221d7488491df0476412c8b0454382962134420884b0f2a07b434487ed0866150c37c88110eba157488c91fb0476412c8b2455d80761b343fa87f1210a1f6496193d31b51150e0f684330d061a243f6855d23ea150c311455d83da10cc222814b109a210442586830a1a47a401d86870d9a1fb43fa90850fb215749618f691b611e563ca81ed0fe21fd43f686832d761a1c17f96cc8f2b1fc43f686830d0e1fd4b5d81ed2d9a11148cd8811233918c6024820e8b175ac47d745439796421224dd10d088a002a196d10d228a14348994209a1ee43a428690ee83df247c62a41ed8da201820a5c6d100c2) (q (ReplayFast.packedGroup 6 0x192c71384a51d0255ac24d464b809e086c136869b0cde0acc03a84a1093626ac324c9a32499163e23393c6821f013c159875f0db201d476586790942043c10d899704da163c718410f80f6013c1f2837f06fa17540fd86930c92119c087803301f64f82324cf0b05663b2c250875f0e3a1bb426785c70baa3be429a850d1bb21e24286885d0a5f18946eb44b7a4f212da159c4cf0566157477842b385663b1407f8ed7041e3bb433980750a5e3bcc74089a324f207cc1458e2a8a5f3aac07f8ed7041e192477642b381fe3b5c1078eed099e01d41598e2b0a5e3bc4762867303e649e44d18eab1d023bcc324c24d048638348258e868a5f203cb3442b381fe3b5c10786491dd903fe07f82b31dda14bc71586499d56093407d8e0c8a5f133c29780ff05663bb420a855d1de219cc03a85d90b9e07cc93c89a31d56090c7438e810a8a3bca2c7d27503e50ace20a9677082a1df440786af0bb2173c40582b281ff105440785d90b9e202c2c780ff0d5e1df4159463d81de135a2b0c80f28cd03fe29785610942128c31e8759099e01d42ae8f071c6a265c07b86931c8a03fc2a3463d899e10542ec85cf0ab2192c71a45618b1e14bc267863d0cee1564783867900ea1044747856101ee192471846778c7a133c20a80750cee370c23b80f90ac119de2c7863d0822133c2ac84150bb2173c3b38e93048a3b6c70b463d8c7a163c20a85d90b9e151433b867b0d3203dc712824501f237e234cce3b1c42091407d8dfa8cf710542ec85cf1c8519de20a85d90b9e38c4325c0f709ad18f63ac858f0a5e105403a85d90b9e19042a2863d1e0e3a3c33c8649a71e07ca31ec52f00ea18f2320c4cf0ab918f634f867324d516263698b208ab3203cb0a452f899e105440785591d961a242c4852f1d9d16262ac8ecb1d8a105440785d90b9e202c2c487590ebe3b44311c6af05671d5c15984d68b1316242c7c4152ced16262ac8ecb0d123b14267880f101a07ec357866b0b12389c252877d168116262ac80671d95158620a85d9264d156676284cf00ea1a7c2ac8e3f0a8e24dc4d3855d249a3b3a2aec80f0d1e0a3438c4559882a03e470482451cfe04a4b3b454780de1cb22a2c12909ad150e35796768a7f3bf41498e2c83e7010c0f9452f8e221dd4b3b45278da626da000c545000221ca07fc0ff0d3e4dc225bc9a31d01107e25b8e8e8823203c40582af0d7107b6161886480eb10bc03a84110a9a07b420f843d086e3b1220fce0d086238220f6c075085e10442a681ed1c163b0c2248ed688231044267812b0d621ad4155842f202e01d40f685cf06ee0df42ea841f02864e041a185670a4e14bc70e84411e0114be2978e0f1c0e380c2a281a706422f12297c4411d5a090474545279c1613ce74182411d51133e2ec85c709860a4c260441f86de0df43d9830e8823104403a81ed1c263b7421e8eec882307b403a8305a5ea38342218ed680eb0c1403a85cf03da176426b4305809e07b420883e30caa0874217836f06fa0c140b3841f0ff6117676e8ecb08623bb2208c42f06de0df422e841109e60aaa22ec42f009e117401481ed06de0df40fd8305278e133c52c9035042d133e2ec837f11661176027842f06fa17540fd8033021e1046217804f013a07b42e385d5060a0aac7579016860b0c142088ed908623ba2208c44508663b5a182cec31d8a10e476341ed885e0dfc2ec85c706fa17540fd83e508220c1422e804f00f6133c78980fb01f2131c054854d006607b4087d35f278e043a291cea5048639fa279d365083d133e10784ce860b1044107842f060a133e76584cd8a9a052e2ec85c71c02052c26344b784823ac2182c41108aa091476281fb0d2a0c14743449b8db21d6c381445d8822083c2178e131c120aac80b845d0ce21ecc70d445d8822382409586b71c3210bc80b85070a9a124c15582e70dae09b41078e13093619243258e0d08a21d8c70785271c361ea44e489ad0e06117224dc1fb0822382434a83051c0604ac35b8e190b9e0f942e3880f0bb20e043cb8e1d041e384c70681f5085e405c283812b0d320aac17384511c1e149c70d878d0f5227144c986d908bb380470b441fa78e0c3a208c411088e113c1f5842f06ee0df470681ed009e4d7c18f8eab04863a1a208c20f0822384c027841f0d1e1a4c7858f07085e01ec1f585d906de0ddc2e3837d1dda130422284a11df24d7c9e389b91ca20d1472595931d623c3419182f71a5d107e10784111c2610bc03d804f07ca0dfc2ec837d0baa07ec10d8eed088a3be49af93c7021e00cc52c88b2841f07ec344820e88231124776431fa79215644cd4307807a106a182c80f101a0f94b4842ffa01a269215fce0d08a2383a107c80f101a0f94afb41f3894e4b8a0f6c1ed1d8e111c77441ed88961144762419f9c22267c0cac1e303ba313a0c9c7dd0acd059e0b3843b088e3b0a0b3ced7086a3b12095c80f101a07ec1f186950cd5040633b850d09420fd207fc6730ce23b4a072d3b102a902361cf81ce80ef143433d87a880e71abc3bd86d480d707b435886d480bb0f0caf84045890e4a7a01cc077009a14fa01bc42f0fea1fc401b804500a20174b5c803880bb1fc40018037008a014402e8064807301ac039803923e101ce220845323d501ae7d78fa708723e7a032d549048201ca022c037003a) (ReplayFast.packedGroup 6 0x190458786630caa0f8ca58867914e240147ab8b3b0e322a7c1f68701231519e632081c7290d19de16d83c71c5d19ceb448443089e4612337c6550cce0f8c173834b0f4e1edc8c646418592190453886670caa197433194bd0c5e044400f83990b562d2c0918acd07360af43248ab3107e168442a87f916aa2da4187860b07760b3498b864b85862a7a324c39b27620dc416195a48c83195432e86630222009c1f19361073e02345a5922f0156177c2ff8711099a19048688ae7019e0af454f892b15660964111958d0a26457a320c111073e48bc2ff84cd0cc619542e085c72b2a023405593611696199c32e94bd107e190459583ed09c612b44a780cf13d6500c54f46418b6618be095822b165518b61c99263092d188e04d81be8b5f0b6c1df83408b131c0454f456196421394596455d8b5e01822acc3c72a8d0036006862a84570f941f1822a8a8b151450b81dd14a515160f181df1405150e38b86130cc619741f283e709ae0bfc07789e70ead14fe0e085f9029514be3db880889e713cc5a08701154913ce37c86fb152510ce030812b82560f94279852f0866112c22291e68a5f0f941f1852f237e11448dd452f887e10e48e3452395f60fb458044eda73a51b2095c42f0256197432a83e507c613b48de852323da1b543c380fb0f0647c438b91e51fe6131431484a31675148e1f284ed07c646f422391e489db0f8c27684f3885e195432e86d5025610bc32e802707ce03e43be902489db13b48e2843523fd13b621d84312399119e018801f07c60fa4233815289bb59ac2208457089a46fa267c433087e3e32233c5350bfa0532095c12b08cd126e331865d0caa199c24d94bd10822da2266c6630cba195433394bd0df22cea25bc42f0caa197436a449b9096210c5b7446787ca0f8c2338f8b1f2e10c47d0446787ca0f8c233843d089246f2233c3e507c6471421b91e4883f0f941f186d3083716cc04d847887eb17dc64a42ff8c2651ca095c12b07ca0f8c17f4307889e557217fc1f91f0e10e47c441f9888a10cc7ca412b889a04aa0fbc1f703f223c2159c5f3277a4ed2115c09b08e9083e317862d24c107ce3a184d48297202c30a926082570f941f18453088246ea087c1e503c22e12080cc6703be369a07fd28d078a4ab2043c3970df6179440d40758b5614ea036c54d01a61b5a027c4e1298d011e2fa8632807b11bc343887680231b84aff8710800f001c0958011000e052c05d84cd0bb2173c01e85a71db611ea01ec007029602ec26682ab0d2a0f8c40785d90702173c2e381fb0f2e117c9544011841e150a003c011000e51ec04382fe800f00441078007083e001c122824d1cf9004626780ff0022157476f401181fe3b0c0088edd0566001c03a85d90b9e0c1c93c824513463a0c2a28e811dc1004600380ff1d8600f404482b3099e01d4407880d03f61a240088edf0cf212849718927135a013c136806d1dc21abc023866b0ed22c8477387fd08e901b63af93a2809f03fc0038689101e20340fd8893003e19ac35a84f2808f203c40686af0cd616245a0401181fe083c76186890566133c03a880f101a202c0fd82930ab2158471487811dc2128c77385890cd61ac43648dc51dc9001e00380ff041e382c84b826d1d861a2415984cf00ea203c2ec85cf101607ec2ae89971dbe38a433c84a103e6249c4d680110eb21d7c3118ee08023203c40693a31dc21abc3be8b410cd5001e15980ff00ea001c7618e0b1dba190476f84a10ece03ec714822b09b9001e2678007008e00442ae8e168023190400880fb1c6900461fa841b009e190477e81fb101a203c1f28f110d6e19ac3498f150a1a043c339807b0566133c03a880b0086128c26e9279134604043ac875709a60a5c4e08e451d2601b4008410180ea1b1435081011d25106e1f2880f101a07ec7678ed10d1e1adc33543f5899e0fd42ae8ece87eb1a6c159876300ea19cc02786c5134649e426e83f50bb2173c2e385d50a7d0fd603a869b05661d8c33989d70d89043e2e385d52ade3ffc29a404f80ea043a023c007099e1574783400787ca0acc2678075101e20342e385d503f6001c02780471d963c2425086b70cd61a4c785810f1df214d42868ef90b9e171c319852e808f011c768904b0a45011e03d804728f60bfe4e082ad855a5a5a080d47b0e8e3762023c0471d2e090c75b4047856612843b3866f07ca133c03a880f101a07ec35b866b0d26011c080810f88ce0182080ce9b0b8e175429a8e8b0a1a37643bf88111d41011e350824303f6203440783e50d6e19ac34982b300ea011c7e192d8808f01d4023804302023f0c03a83f51d5a143424d410180f6119c9e380fb1c45013e00382b300ea384c70c8e090ece128402782ff2499013e70986a11c06021c4e04007856601d40038e131c121a6c0278df908361372027c71d01ee5a5a003c10f0d360acc3af86d90e3a01d4027864f0202001c74089a1134a26bc4ab84b71c7e03dc71384a509d912de3988297053651ec73f410180f6176421680f924d9001e03a82b3009e1a4c087869b08ce192403a82b3000e040493c84dd093703ec71b4101896e0402003c2b309421a6c33780751dfe001c1fa841ba4f21922003c3db0d3619bc36c80751d02268c93c9471000e106a027c10f009e086c145804f043609b433782b300ea)))) (q (q (ReplayFast.packedGroup 6 0x12dc2c4843305861b162d885448d73073411584b68c7b1c4c26044b7896e197433187570caa0f941f383e301de24942618e3d098112de32e86630eae0f941f384b70c2618f225bc65d0cc61d5c21984b7039a018415e85b30c951ab62d9939c896f126c0e686a1096e1a9c43286630cba0af43ab46a787ca0f8c8e591eb086a4822350c4e709c22d020bec17d01e510ce331865d0d421d5c2198543039a0f941f1847501360af432546a18a8616260e6822b84561624325c1e503ce285a2c4c22b10aa0f0ca0a939c84571624095822b00c116262c481f30b6616ac2b980610c96133433386a103ce2c52350c4e710961a7e2f1860903ce18ac3bb8b0113162a2c91a8f57092e2afa333c1e715f513361e184cc8c9716242d5880b0c3a521c1e1885507b20db430093928b1307cc2d985ab0c3a198c32e86550062009c00f866707c61a7ca4383c310aa4ec407286d505861edc40087130fb65accab644ed88863e22266c8552829119e4a7898c83e70f941f3861b03e5106e30d875709b107360e68b0f08ce278c919841b107e217c42a82bd16c22da46778ab288370734587864b14e20e7c20d941506e20b2416195c10999119e00f8031005a009c0e68b0f0c9629c41cf8e952b32106c9b08b4b08ce2a7ca01922b107e1e743d395811599119e0e682c3161d106e20d8467099a07341648b0e899b07341528b0e88cf106c56681cd161e192c538839f0cc6197432a8031003e199c41f885f16c20e4c2c4846709da48bc0a985a70d42133437d9231297d1a8659581cd161e192c5388b610d42502c59d46a1a882138c320c9eb0c5f220435744ed959a0734587864b14e213b433186550062007c2ff85fd0e2213345a581530f4e420a233cacd039a2c3c3258a71073e13b4331865507c6119c29d922f169617fc3d38711099a420a2c4c1cd161e106c3258a71073e195433387f70ff21edc09585fd16564c4407d93fc8837106c0e68b0f0c9629c41cf86630cba19541f28027003e0f8c74a82c9057a0b0c38884cd2572086c901809d0c823e6c3fb87f908e5106e51681cd161e106c42a8b6910be2d843258a71130a2d2c1cf84ed0cc6197432a8031004e007c1f1802d1d2a0af4acc8711099a2acc3ab8727244a47648d6908107da14340c681a3165648548678fb70b3a3f1a20dc1cd161e195400f96ad0586086a1f4c7b30b56520a0e6c41b07d22b341e684ed0cc619540188027003e00b4a4383a3290a3a5451695990cea494c09d8f570b121c64841906307a2421c3fb81cc88370fa456683cd09da198c32a841b07a22044a4386a5290a28b409d90631eae1c6220dc3e507c61a84356841b0d5a18bc3538b3a8c5f1ab43178a9f165617bca0189e912c604ac2b984ed0b5616845a58b5507da3f6a357c6c30ee518be1e6862f2462521a317c01f006200b4013959916560b1c5b084cd0d8618ba356c1e31459073600f8031005a009cacc84ed0cc619541f283e3039a033c38c858920fe41d4837843501f611dc59546a187d22b34018801f0d421a9c51681e914e226142ff80d113211a9e1f48acd079a4014a4346a1803e00c401680272b321a842c482c709991a8600f8031005a009cacc85ef0d820e3427686630cba1954333881b13da220c31794bd0d4229c40e580b5058e52fa350c01f006200b401395990bde0e3440d89ef123e199c32a865d0cc61b0431794bd075e1b4c1e98b2b2a6e04ac1f48acd09da198c32a813b1eae1c643fe90868c5f17bc1c6881b13d622041f48acd079a0f943b5871d2632521c929948514590fa61f48a7103d228b435087a70c5d1a861f48a7103d228b4350862f969616ac31746a187d20b9c27686550062007c33385070f6e05541aa906487d30b9c27686630caa00c4013801f0cce00b41f48b4b0f6e1e9c35381530d421a3c38c95990b12420a353c3e916961e9c2f584ed0cc6197432a8031004e007c333802d0c5e15cc2d08b5509ee59c428c884d12c652f44f486a52c3a5664163858887d3078c516813d0b560fa2339c67323223df2350c031003e0e9435046a587ce0f8c2ff80d109851a860678ae302a6073a34fc6630caa0f9c1f185ff01a2132488b87128d330344a4d4693a76a499c642464b8586198c32a83e3153e192c05580b516760b2433cc7130989192e15e8ab304b217cc3258acd072213b40e588b111c6081413a464b8cf221545b486670caa1974331885f297a0af455983b90b7e192a33cc6630cba195433393b1057a0ea41e18ab305920b0c5b494bd0b7e2a7a320c83f2a86126a276c64109da04443208a2d0d262d2c08e8acd279e171c2e095950bfe0e8c0e78199032e198c32a80cf0e3216247bf81110c8228b433c86938222190451685fd245e0e7ca4246799696047456683a307ca0f9c9e781cf0b82394a1f4c3e307d2594a337c39b27b119063208b0f0c5e15cc08886550cce0f8c2d085b30b562d545958b4b09ee19bc33c868f167617ac1f68693159a1edc3d3918d0a2a0f444b189e92a411a4e2d58b4b0b662cac3478b3b07da198c32a83e305b64f3c7ab93670b82162438c87f9287256c48ee46798c82521a337c62f0b562d2c2d98b2b0c822c3c0888ae70cf22b340918a710cde0fb459d868f8bfe5122337c5ab0cdd19eea2086f913d6253c25646798c5e16ac5a585b31656) (q (ReplayFast.packedGroup 6 0xab4325878700ee1fc41bb87fd0fee0dfc1a1800706de0c3440785cf0b8e202c2ea85350cce351c6ad8d5d1a620edc35c86ed0d063bbc33e85670d8a355c69d87c306a23aea362c8611ab2139c30392b70572338a35cc5d50b8e14d4003837d06de0c342ec86b90d69199e33386c50d92143475c823b1d351b26756823b1d151b16752823b1cfd1ae66ad86f90982353a35ac0071d6a39bc11d8e9286ff001c1be836f061a0dfc2ec85cf06ee171c2ea86b501f654fc72e86d5052a0d1434380390a6a132417c92930d5a3b3c71a86b91dfa143478a46b9993230c405a8d4e8d5b1ab493d8c968d5b1c0437d8d5280ef0ab43258787000e0dbc2e3837d0baa1ab47038dff0ffa383c29187f71c3a0c3470d82f50d721ad472e86d51c2e1a1c29a8e090a1a01da35cc0071bfe381c11d8e028d5b0ab432587870ffa001c3568e6700c211342208e5b0c8e397a356c7870d5a1a1c36a86b5048e08f473e46ad8ffa091c35680608d633aac17a8ef48d5b3ab4752844d1c0d0be600382f91cb239cc17b8e4685f3393c17a82f91c911a96341867d8f021c4a318c187175a05945db42ad800e39ac75882ad048e384a156c6310cfa412c88f82ad00a2059c030467d800e39ac758823b1d1d198e82582ac8c633bb40038e6b1d620dbc2e785c706fa18c40d681b10616392c9178ef90c660bcc3128c35039203ec71846319ca2076407c8e408607009c1818c12857f0afc22a84571dd111769a3891a82cf059c22e42ad855a51ea03bc78d0cfa01dc4e786cd10f6356c37d86308c97001c73c8ebf0c96091c70f464b800e553c3318ebf000e39e435280fb1cba192a331cebf000e39e433186a584763a8234fc0fb098d198e77b837706fa412c3318f0f087611442238ee71e063b54453831e8cc717642e789788cab1124030464b9e363bdc0038e7906fe17641b785c7098e38e414a84a504e632e22a2c4c71d324a3a2a1c37906d60c2a291c6b1094f00ec36a443381ea51740ef8c12883f449400543f5840a09e21f2c001018257b21f1c001019241320c1d03b1e62060c7a142ff9eee3df421d8f78839b592c0e6422b80364d4a107c20f04563fd42508fec8457129425391c4841f48047fc84a3239d07366d68db30af22f52095d4c71cae319207ac1e103ce3022013c1e103ca2dc200fc38718a9000617f81cd03ce007c000809b07ca0f8c07a400180022bcc0958573004e007c2d885ab039a083c3528afb09c21a7a107c00115e604ac00f85b1290d00c64b1894c804f007c0008027163608ac29140278002207c00f83f508660732006c4e7001a406a00fc01f039a0004325401f80021514000820f142e150c0958599160e0574018802702f2168c21786630caa007c1f185f9270e264454580d115f6107c38c8701216d083e2a1812b0b46000433186550062007c2a281c10bf24e1c4c880d10e321ab40f1812b07c6287c5128a0907da1c04767820f23b91ab600085450d4317e4a28467f8c2a20d22a1c0010a86192c0e645438a8616b4030465d81f2136231ec5c70b9e18da000c2c3000116261df83f88ac3181c80d44f39086500a24dcf27047a092c8bd43e7849a09247b1428787764c5a0c4c6fb1d19052e950808681eb16cc23a402d81de1362000c2c90002198c32a83e707c60a1c31e400185fe0734000802d05921a842b0402d8002197432a802d05921b52016c6630caa1c6407a92070caa00c4013801f005a0af40c4821b28fd03d616484f28003195400f80f50b120004331865502961c5407a84f3240e09248cd40018cc619540a5871501ea10bc17f83e507c61ab423a9097001613cc24d91e9239248043fb87f10cfe466c5ed8035034e000224dc6630caa1c5424d46ad8ffa198c32a814b0e2a03d417f849b839a13cc907822b0935052e0a586630caa1c6442f949881eb0f941f1814b09b24c64356927101ea11dc35c86d305fe07340f285b3143e139451a46ad8d720bfc35681cc8d730f8c1f284750296136407a814b07ca4c641f1847505fe073404d92712739199e0038e671cb6143473942ff82960bfa143c14b07ce0f9414341f3887611547c3414b83e6073433385f90d72052c42e86368d7307cc30981cc8d4f17ac27b811d2ce1199e33382c90295199e0f981cd0d8a150a293c0f90095148e0e683f58b62150a0f9c1f3108617941fa81f30c0e052c38e8c8513f6254431585270c5601842b9812a883f148c57943f582960fd4164864a87eb0fd42708061083e052a1fac3f502960b2433341f382961a9c0f986b88d4f1a9c0a581f30da60f941f184770136079451e46a7829607cc1fa8b45166213843bf877d0d4d1ae61648432886b3e4c21a8f9e8b13086c00543f587ce0f8c1fa84c1098a0f9407b89248a4f15cc293453f872e12deb2f8c848867210c4278b1a87eb1de40a5c589096e10cc35c814b07ea14fc2d885450d921bcc36c8a5e8de714fc2a283f503ba287c36cc4e30e751b2653c81dd1469052e33186550dda1c442fb85d70295162625b84330d92162429f86c4886b10d47da46c9896e162438186f30db212dc1e186c90cc61954018801f07c600b40728713269217dc06e84f31fee41ec8e481c914be29941f6873ba6760182381c855096d1bce25b84330456168c0e646d98db212da364c4b70d921b6629f85888d93) (ReplayFast.packedGroup 6 0x5784536493f927e282a4cfc99f03f6273c4e48f2d04763cc24e4c1a31391273e0fe81fb20863cbc1239052939308f4822419b83aa0b240cd49a383fa07ec3d389cf1e7d25b62fb9348927f048c4ff419b9346075432b866913921edc49f801d005e054c0cd8a0b14421e9c0fe81fb12da17dc84789ff202a048c4e7d051047a41724b6ca310cca195c0fe81fb0e22286c37c917d227a08f47dc493f803a00944b6419b803a268c0ea8025267602744d181d51392007401781530336166449f903b030606340cc8f2a83374cec32f865703fa007401281fb0daa027489581fd03f6066c0d28f2d1e7608fc79749cb9396066c0d281a71e61272e4e58f7b03323ce24e5c1a3032e41824e4c1d512e7184c8fb458d8bf2163249fc025005e05e20eac1d503c624fc2fc81d515764e1c543897316221bec96a85a30b322bf46e38b0292e74cc449fc1d503ba25ca0eac9a31426272441f885310ba28e40ea893e926b168c02341d58762268c50586650cae0074017866903f617e49c38a050e2624d42c687b702a628843d3862d03aa420a4e4d427134624fa4e2cb1110822c5a4dbc205228126be2fb92fa935b07f4100911c93571bec51f49a393464a242d8865f0cae00744d5809b0daa510c5888aef0d86184c98d804715ee103c57e84e307da471a4d5c5b1037e4b5400e802f0bea17e40aa49a586a22ada4d1c9a30b62077ca1d8355148d268e4d181df075e0e342d8928907a6246c91a89a528824c6c96a85f914b526961c683d3123648d45678a750c5a4e1c5a68eeb1349268e0ef85b12512268a4d3c6112785269655094031679268e41f884d1342228c53a49a1908a21345b5499f8236047452349939326267c839844920d1267e21b843d20d5264e79a8f3308623cda4c8c34d06aa2b524bcc3ed15dd25d60b8938a92e7078c52749718b5a18e24b6d33b0139256e0fe9198929b1864afd493f83be27fa49cc01d005e08040fd830d06161ecc0a7493783fa08043f08342926b1bec51849338cca195c38946b18d624aca26ec07d010a2492267c4cf1e8a429c0ce903c899f133c79b819120bd133e0c381851ef107e626e966d03f2133c7c3492d8c2e108499e454d87d21534a8c492b8bd62442494c71d09b122c64948d8f1162079c6ba4929a8761a84494868f1d2a04441d18d350ae616642d18d8d0a6a3622494d43b1b0a16b46bf89290b463622494c6a1270e32a4a0189e912c61c042f7943b0ae650cc5e485f907da16646c68dc709ee34d428b8111279d24862f483ed096122c6494892d1266364c1de940b1b0a22c449593611b122484574893509c235fc04d85b30c4606f4b3e812d02b234d424b89e3116e48cc0ed8c8501be1c7426c80fd010a0f8a49ac92b1266364c9b08d89281636142f488b1124224d433a92711a6a170c24b89e313da48cc4a892b50c564b2c3dc85730aea35fc9a78d8c926b24aca058d8511624d846c489210156033c65494030e021ddc4f585730aea16044a78d8d1afe12b404d83eb2a2924ce42a8928925b21846c7492b979224b44308929858624a44958675220e2f24496c1e51b1d24ae494839f2816361465483d906e2248407d903502762f2432887011f7a068c8d94929873e502c65489211a6a4a641028d85195219443809140924708cc7a84921907e2484a138d8e9243210c2668d92805300a4011878c9197585cb0e48c988425a52461c61510b60f0c41c48b38bf2485a458c6091b1e183c6c9860d1b1a229e2cc89e6914717e460e48998e9e1d242a3488b8c364b32049c099012600ca444c7110e260a44947472da2424d3a32dc7e102e215b2274c43b09d24be439640a5814a014c000422f8cb20b6c32d864f045d221e36b88c3098921ee3ed912290ef1b8435b854690e7131486d800a901f1f6c40340d78806035c26147e589ee18142a847ab8bee18da3d4d13f0b46277a3cbc16902da0f923cac61b091a1d2426d40018002412200cc00100311e36000961e8f170004a5447818002558a3bac00129f11d7600093148ea70004a16474b800252ca3a3c0011eb51cee0008e148e7300043a9470780021eaa381c0012c151bce00095a08db300043a546c980024d32362c0010e711afe00088988d73000492b46b180021f9225ac00109691a7e00092448cfb0004383422f800208ba335c00128a5050600081408ccf0004655466380024a0a32ec00114b1192e00092ae8bab00049864547800219aa019c00100650df630c8e9c860b51ec32e42f98876493c2a3416780a201ec231842d0ade39d4207407780ee059c0f642ad81ee4c420b3c0610baa01dc15682f90d820c141bb837d00f2059a0d8c07903620afa0b3c167114e0afa2eac2ad05f217642e782af1d4d14d627b837f8bd659c218fc05108190be61be83770d7e438c18f42bf9faa0d1411842ad80c201dc1568535000e0be429a8007087e0dfc33182be8a6b3ab42288eaa86ff092472f42f98492399a156c07703db001c15681ed1cb10ab60038249048639520f6c249047e39f203bc64b0b9e175415680770ffa1fdc3f881ed05f200e42b5908506fe14d4030866708721ac2333cead05ea3bfa29acee305ea3aa21bfc0071cce397c748806083db0ab432580770bb2171c1bf91390d3e173c2e387870ffa1a1c407880b0cfa18cc0f6437f86fa))) (q (ReplayFast.packedGroup 6 0x121c06885ff125e130c3bc8b1d2d2e059c26c4333866611741648abb92da267a199c2c9058e007401580dd06660eac47e433388ba256c0fe81fb1fca3f7411f823d1ffa3c843be852d0666136247eca87149e02d457b445d960203ec4ad877f09b214b416481fd004a00bc1008333262207441b383a308ba1cb41a183410aca06b40bc445d92b61dfc2968b01004a136407d833303a2163c96a931107460e14b4b86570cbe07040b382c90f0a24bc16381fb11fa1084025845d15762a1a47ec0250b1e197c00e842d013a2e3c22e8b0b15ee23f410743338592197c01289ff133e4b5c1994b0192b61dfc3c382c903fa07ecabd80fd16020344a03899e960302ac16482c705822aa41c6885d08bb27141d781e707a6117459b4aa995522a1c57b8259072e1c0499c940292b7256c07c81fd03f62c048738f63048243ea580c2c901ee03e458e8b1b12b60b1c0fe8b01166346048b68fe5165b09cc2528a8e960303e411e823b1601256e3c380f912b52cae1cb94030e024972590c00b1fba12948a04b1d83fa07ec3c287830937126c79390e7048a44ea58dd3a7125e2c562ff899e90cf18442cc8866961f07f40ff83c92abd2c1e427884b16212c0e0e083a524c90a6e0fe81fb1e4e3dcc794877d05363f02580c1fd03f63d443c38f84956f2adcad74afb9096210c5b54af38b8e17249324aef8e86541a573c5e52542125a55dc20515752b762d692d495ab07041cf8a1a959b0e940e08865101607549324ac983fa07ec111834d21a92afe0ff81fb074a0a5255bc84f10862c5a552c707154914ee36b80590a752ace0a09286832713ec2ca8617084e064a552c5fd0cc648f254fd3c92d152a6e9ca86bd10692a4e108877486770cec19b838280e3128c21889c726ee01c23c9c9150f251f562d981be85c71f54171834489fb13f4022403b8076577a545c701225100de4018037101129e630c8a78950321442d594e70fb61cdc39e8707100529ee38e90088b7f0eec2df414f829e066a3f2c5750fc9035e2ff80d6860f111c1834a7982e24dba2b0c8470ac100a600d802894e30efc9534a6d8c1e52da533c8b1188521ee429887a94cb1c24a484a5f800e399a52dc0071cf1021e425808694b30ee495e42eb871e585a137c27304dd089e1ca82ea83eb07d4113431987660c621afc35f2bd11bce1e286f28d93185c3644313a1be0c4a3c0c6c50f012956146967294a70e64a0c41d7872e075a525c5ab1d5d291e4c29632948739d44ea81c5038610a41f28033080e4b7a3cdc2e30f3528f627d8593119128e61e188550a1128d6a8c86d707d128c61708169265d28b64f488fb132128960cd899e943707fc100880b07860e0a0bbc61702ed27160f38a9a934326844e24a199622212c585819b0c724e1c0a74177804a00bc21095510ba615c49a7859f02ed284e21684d893ff0eac4ff49a5803a00bc4d249ffa8fa293a4d2c155127d26461a582cf2c5d23f657e858115dd1cb64c889a515751576210872c83ab199432f882f07aa0d9c0ff81fb0576075447e8295019e03ec069899f07562aa45888a4f15ee27742ae872710a62c5a2aecb1103fa27fc8b581dd09c6157450949ff83f627fc7af824121e927fe11d823d1f0123f614881d50cca197c417837706ea195c26c852d01fa059c4444333813610b20eac6650cbe20bc1ea837706ea0d9c07b81ff03f60a5447e833303aa293a47ec6650cae48c4388455791fa3212199c1c70cca195c38895e12706121c01786692522184c98d833309aa147c2ab85049393210c90649ad8f4a1e84326493989c601820a7c8530c2a16c40a782f1127126ae429950a829f007401781fb0b62168c0a787ef06210eae0ef81d583aa078c4ff41d583aa213c4268a1914d907564d589ad1496272453a81d506a2000a0eac1d514c217ac1d58657003a256c04d8a5527761b0c1a891ab23124f443f9850d234127261e692891391219e42e8866935726ac0eac1fb2a320f340ea8a1a935728b453d89ab108a26b45258a610bd61e741d5835127a126ae1e68a31145a29ec53089ad14960f344d581d5148e29b4432834b0f4e53b48db8a550f86160453385a1234926ae5168a7b108a29842f589ad14960eac1c686650cae08040fd830d0742079c53685b110ba29d438989ab2c5600d44f189ef116e48cc48f8c8507a6183c38e8323144928b61e68a2d0f3a28c442989c89463200c2d889c8945b29842f58a2d107e21347e98a74945b26b452583ab27a226b41a88a4a943f0d441e949ad871a0f340fe81fb143e25d453383af03ce29b40ea8a2d2a3226b45304a2d83fa25d453382010c1a07ec2d881d507421564a8c830b061a29ec53081110f3a17ac27b881913c627a445b923312c64ad464285190e3a1524512cd0d03b5287e41f884f108a29b443d8a7a935b18342f589ad1437079c53649ad83fa0f340ea855914f6286c4f19233256a1ee44d68a432036286250dd62b135628669448a74942f0b3cb044a0b8c0e209a504c5e510863662502c25925d5280e307828693bf273c55086f9151d275e54d884b1541273e38086fb1679268e37d8a9a927f195c33487b7127e268c4e7499fabc24e0c536493f933e066c49f81bf036a273c0918a6d12b657843fa85a103fa0094017820102fe0efc1a149cf8336291c0f08ac89393) (q (ReplayFast.packedGroup 6 0xeae001870286db000c379434180061b62199c0030d910cb600186c48537000c35f4201800612d20ffc0030d3d07f6001867c83f7000c3354141800605020f5c0030ccd075600186628337000c32e41778006192a0a7c0030a8d00ce001803281e70f241e3823281cb0eec98e4039913600e48bb823d1f6100e6125823f1edd00be1e5875280570e8c74a402584b255da00ec3750ba220ea001c6650cae000c00e80250e260b0c0a74025803a1de416482c70056000c41f86650cae1c6425c84bd004a4d2455b4025890e009401786691016186ca858fd315de13541ba82370c8605dc844401d8056000c32b801d0072039416480f303362adc9dd8aef01ee18fa079c0e5059200e401580030cae00740cd840e81cb00e4001883f03fe080415e82c3287a275c38e80e505360e141cd82a51096507c55a8acf15d2096492840e5800600e40ff82010c36202c15e802b0cbe0094072892f01f603dc079864703aa0ffc51c842c83ab195c0fe801d005e19a40fd93bb125a141473484ba81cb000c01c81ff04020f0c56a82bd005620fc32b801d004a00bc2fd8af3277603941cd82a5283e075449f956d14c207ac51041d5805603e423180f2833720fc55b8743293100e60158003107e195c00e863b269100ae001883f003a00ac0ea819b058e0b2419683332692509c2fa80dd075600e457e8a8711fa1c047f7871b12f10cce0cd82c903aa000c41f865f004a00bc55b87432a163f4c3e3941f0f120d9c0bf87f50da610b498c84d901f203dc0de931113fd0cb60cd82c903aa000c41f84c512da03dc5778ab683370754001883f0336121c4b68043280255d4262814f0402172407d8a1b07360a944d2884b1699066e0ea8003107e053c15e82c305360e6c0cd89d7054a0804a0f884b156a2b3c57482051591053e41f89a103fe18e4a13814e8537000c41f86650cbe07f40fd82bd0586277c29e8a1b0eae08049a4852d01f2480a100cafb0cca197c32b866916ca2104a5e41ff8cca197c32b8669160e549c58541d583aa0b1c1618003107e199432f86570cd2080438889a1160e17dca938a1883ab075484684bf04020b240ff42018cca195c44441ff81a2000c41f8aba83ab000c41f86650cae42344b6928f0e260b2458a417d9fd2467c25291b282ef4b4428240f38cca197c20d933c80e303cc0be9209089e3e9a021c0d12a6500e61d58af6800700e4332865703fa000c03880fb00860b0c1eb83d50e262bcc49789df0a7a1ad4932404380e203ec021817703a9010e01c800300e2010c0eac07101f200e41658b0f000603ec332865f0cae07f40fd871310ca066c9d389df0d6a0754417967f0ff227720eac1fd003a07fc012802b056e1d2c38e83ab149e1a4c58b404381f2199432f86570cd208040ea82bb00861d5c43296970f16066a021c1d50402197c32b866910161e2c0cd80f90086267a0bbc1ff03f60db42574071800600e40bb807103fa007401281fb00563d443fb878d03360a6c07e404390162c3c0218b0305950a6e077804305360e7c579927085372b3416541778072000c196865f0cae19a4100833301de010c0bb880b24ca0f5c165878b144905de02186650cbe1d5c332865f0cae07f410081fb1ea21b543fe87f1068605dc0de89ff10c20a6a021c3d5008505de012802f02ee05fa199c039000601c407e432d83fa07ec6fe407183fa07ec7a8866503fa07ec03880cf01a23bec4ef920280e307f40fd8dfd0ffa1fdc07b866500e2267c14dc2c30d4a0ccc90140718cca197c32b801d03f600ac429819b2636277496a967f01ba1d5c2e386b880870754165400383fa07ec00180fb00c9000e0fe81fb00ca01c400182c301f248c402140718072199432b871100e10196032915921f608f47c24071800607ec0ff829507422afc1618a248087197c012899f13fe4d2431c809b124a166c21640038072199432f8657004a00bc14d80f901f6010c19686d5013611a4238846f124a4a3c38a8b310476000c2ae817913be483c80091dd23f200d403890d2865b010c33286570682117419685c707ed117633286570b820fde389892e8683199432b871516590cb632f8657267a24cc49784c50b92059a021c6650cae00740fd8e770096296c7ee804322760cb44968e75277619e2196c1fb0016199432b871522822c843b38b3c808707ec025800b0cbe195c36a842f08e211bc2ae9133221a1fb400181a70c4a128c021832d07ed0a6e32b80390cbe07ec0fe849b0daa1994389829b12e20cce19983411542271437c81e1150e2a3ca058a3e86830ccc4e786fb03ce0784588940b14e90cce4d18b5c853707f40fd9181228208f47de403983fa0b0416382c912b611741998b01007202ac07d9427163a2aa44e283410536096439681e7166d1cb63808b2b047a46021a0c1e7155d00e64ad80fd08ba0ccc5808b1b12b60b2401c877d068217f43968924965b2cc411f92091ffa2cb49104b3183fa2cc2396c1fd003a00940fd8b3b0e5a19d404e84210096092449bc23b22f51cb632b86690f6e20244dc8800868307f4100931103a20d9c1d18b3b0e5a0d0449b8fc6967707f40fd858fa356456411f90fa807307f401282010a5a13643c4931103a2421423483670746163c936803904fe0d04396800296370b1c8464b01866607044ad865f0cae) (ReplayFast.packedGroup 6 0x116c431893b0c1a27140b28aeb077e056444c85ed139e43441b489ff0689271644c85ed105524ee30688990bda1a4c4ff88c290c7226439687038aee018222dc72d00c21c0c50c860b113217b40ee89df12be24ec0e3860307b60f841ee857708b622344358517011205640b287b9022206d450d4703939e25b43818a1911321cb44318b1f14ba15dc2fc89c490c71c0c50c860b0c061a4c1ed83df13be218c4a484a909561c04055910714ee0b145204703939e1c0a50cc60f139e180c34982b312da2cd443182c916ad273e43086928c071a4c43086030e07177c9a446038d262184159872d0e062c8c50c8b2f0c060acc3968b230c1618e42b986930bf2295ca2189ce94330acc3968703164618e42b98a188e071c0c9a449c58d2622641ed83e11441180e31b86030c7215cc349889907b60f84a2189cf138a288684781110a2e277c4af49c5938a28024e7c6931132273c435882b077e43443dc81592be9273e1ed83e107be251c43589630f86145c08d8a0e8e0718e42b989cf0e05286e34988991402283c0918589141927fe3dc886a8e0717dc4ff86390ae61a4c44c8a190e06510c51d4a198d26230c3dc860d10d527fe34982b316b22cd4271885916ad273e2fc860f0d26226415983db07c20f7c4a389630a2e273c4ff8a692886057450049ff91320f841ed83df128e258c28a879d0a2e0444349811b024627fc43587c3288628343378a0e93ff1a4c1599443144d273e34988990566223453494430236289a349c9ff0d26273ca148a1493ff1a4c4ff8b1905662c1430588990e5a2bc42bb83e107be20fc42e8b130bd624ac499888d10d6226c4fa8abd02b21ee456b901b12b22aaa4ffc8990bd60acc3498b050e5a2bc42bb860d1056059443d8ad693bf0f841ef860b1285275e2f58516939f226415986930e062c124e2c15d1055256e4b68b4290d70f841ee886a91331a4c44c895b10c2268ca128a6293472184a13499f8bde20aa4adc95b2886256c4b981dd1445256e34988999fd62bfa446c60b105500c62f484ab0062145a159c5990565218e1ed83e107be17bc446471596664d8450e42b3a8760aca35fc3db07be17bc9de940285674c6c349872d0d7e1c54159889914a10ace98d86bf0e2a218c5a18a7d0e5a0acc597486390b618e238ac7150c72218c42d8b6c8e2b1a4c58993a516311afe98d87150d7d22665788af90567138c31c883f05651afe30786bf13ea22e41de860f0c224b5431c85c3107e209464287b90e3a15aca2a89dc911b1be48d8482b87c20f744154429907e25b20e2c487111a13ec0e281c3113205bc21493629133050401984070a6d1a4e4ad85b128764a2434993f30bee226459f495b93461a4c1f081c703c628743478e9502220e8c506943b0ae6168c511837f109a21144cf8a3292670f6c1f0849711fb1e9c97946938d2650ec34987171266077c53b469392b61a4c0f188fc8d2716c434949a58f72153a349c693134521ae35f886a8d271a4c49985b103c628ca4cfca3b0d2628024adc5a30b6215cc4ad899f1347077c0f18a00933f17a41f083df133e257c4d0c60f1285267e2fc85e907b60f8428b8111245e0e941f083df0c1e078c4a18a0713c62114a014979881a102c00b968292e3276428b495b83c616c45114933926620ea49fc3db07c20f7c2f48577095200c428a483b87b60f7c41d49338e5a24e247ec5b11475226e1f083df0c16489c90642b387b60f7c15948998e2a21341c6872d07b60f7c0ef8a5714ba510437c84e327792226210934f0fe211ea43bc421122520ee1c685ef0df221349de9440905f0b6c66f482b8d7e25a42a847ed93d6253c258479792c2145a381c60d07c20f7c2bc892b0e051e3621093ad2aa11c0e4b487028e731f649a7472d8e361ce42d6931b0c261cb239dc3db07c20f7c2f789431292278c25894030df22a8a396c72d0e7616b41f083df0c66177c2fc89430f1a278c99d8b130e2629423c5c5ad13cd1cee2d686390c06183431985c30b8a1e2c307873a8f17216c3c58b048f1b4cec57c478baaa220ac9a747818df22d3a39cc1df0e711d7608881be8e7316b41f083df25aa4c6c31c85df0bf2297438d885314ee29f437c87388e8f026c07e473ba6762c6239cc60f19ed1cb62d693ae8377026c0dd47158be617bc52e47138df24ed2159c6f905651c1e90f89468e070f841ee815d0aa11bce1cd92fe8db346ac7da824122f5110e22191d7086e47ca221c44f0886470a364c81b0bde17ac6ed46c59826500c632448d8326185c2fe81c10b2a13ec2b3934f085201dc446848d091e000a35fc3df07c2244235cc6d308f91ad604089988d6359fcaad46a598a22104629404f809e018234fc38907a51a4e2fc93c08cfb0f1cad3822a8cf3099c054466b81f24082334c0f9056d199e3338f7b047a43ba333c23b04823d62332d0dd048e4532331c033029a054c06196568cbf0164af2465d874a4c4232bc5eb0c970d349fd46438c2626ca31dc68b0dc6053a001c0031549151e0018ab2897f000c54044bd8006290a052c003014912ee00186b08127000c04944b980061e5a25ac00310ed12be0018898845f000c11743e380060f8a1f2c00307c9000600180008033000c00c447180061e02237c0030eb9117600187468837000c39d43f780061ce21ebc0030e0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189438385e507b60f841ef89431292502c1648b3327422d3a22dc1e508b5180e41288270f721c743c64401ac4e11cc200832c89630964072445b9086002422d8a1d0c4a12c450385018e021afa258c0090c4a116c50e86070bca0f6c1ef84b1129212a437c82c7146512c61f083df1285116ea0586928013116c3a68501001212c40f286030d1e1794421860707c20f7c0f3894313c61cb41c283a5073e206c544870115f11cb642185e507be0f84303891113ea321438e8943131218ac4f1894903ce1a3c91781cf0b8a02ac067873b0e5a2a4404382c9167d1cb627984e12aa22a32301c6070222180c396888d0e0d1cb609e86928e0f079c57f460382221794421860707c20f7ca058943111a26244f187150c5613cc27286030e0e0b245a74707971e1922301d40b0a66180ca70864995c6281a301c2c3152912c642184b1158a1c1c5a381e703ca2c149b08a268963181c0098b350bca0f841ef81e51286289c4f18f5709e62a5a009c1e728162c12004c5010e9a00c42588a2b00122c340188845127e2ce422c8013024e218c6df8b48824f00c405580cf10761922009c031027604f449e400980621d3428084b11456004c00483cd26c22d2430781f128162304396889f0c06049a258c03103c62c3449d8a9d00620f6c1f083df0c1e502c59c84590e02250c4a484b1015649c404685fd02221cb249dc03103c62c34918860f15c6033ca0e872d80620f6c1f083df16921cb44b8463592862a744a48634911b0f841ef85eb13b20f6c1f089d690771c0454e45018e9a116c018888d0a0220ec5a98a39161920ee41d84cd160920ee51c883b0f8e2c4a41dca390bca0f841ef884b0c12250c4c489e30c56021c2728a8924622be2280c03107b60f740f38b5312762ce43e38b5f10761be42718b290b3a1ce421085d30a0254b48de91ef0d1a12ba49dc031128e2d7c428893b0a11251e018884d127e25160f18a2a927f00c47759005127b2d243838aca92770d9c74a488d8e9a22345a1803116ce17941ed83e107be24ec58c8609128a251c4a78963127a49c404685fd0222145c5a8493d80622d9c2f283db07be02ac06784b10e022a9a49dc03103ce2d9a451d63d280522360188b670e9a502c0f38b1890d71cf41be482b907e00c4537884f1086212c5288a7d1eca29da3a6c03114de17943a647ed81de12f23a6c03114de1d3430383e107be1fb4528894113f620ac42fc2bd148920ae0188a6f0c0e588c1648a768e9b116c5348a7d0fda28e4528445b88b6228c528874d006229bc302882b14fa277c446886b13c605640b287b9149a0efc1a28369006229bc868885f058629dc0438a409057116c4518a5107861d340188a6f0c0a20ac0ac8165149a21ac3dc834506d2583a415c45b0e9a00c453786051055228e22d87ed8062079c537474d88b600c42f28a6e8c930f6c1ef87ed2c55116e3a6845b0c924d849428dbf1146116601885e508b1228e055803107b60f841ef88a316722a7430689338e02250c4a484b0914702ac1f083df0c0a079c4a189490e7522660b4816d07c51cb6018872d169217a459c486380620f6c1f08675039e2b2c1d287a7153a1e5e28a92f12455192622d874d0c911cb62f085e316651926306803107b60f841ef872d24a604ec33a8f570bbe02ac064894310d620ac4a489e30f7205640b286490e76079c54e863516711cee1ed83df151218d457c46498b12192456f94d315051cb630683db07c20f7c3cb85e50e5a250c415839f12be278c0b288630a2e180c0888ab91582073c86882c90156033c41f873a90c70e7c0c08ac30e2a0e4c57090d1107e0b2416194412a76206a3cbc0310f2d1d3622d80310bfe3baca0592530e9a18343cbcb490c062b2a3a6c6050e5b079c57f860315791c1e2f589328c070f6c1f083df0bd61e9c383445b8062116c5158a010bca00c4515860507c20f741ef86030f721cb47924603806228ac1ee83e10c063c944b4860507be2442301c0311456180c41f8843109628ec7e98a328c07180c5078031145618141f083dd0e9a05942a846038c0628ec0188a2b03ce28541cf960e8e9b0f841ef872d922225a2301c03114560f6c1f083dd0f86283c3018a23126628341d1872d02b21f944b489610a2e1454088879d27b11cb60188a2b0b121a4a301c0311456180c349c1e71429180e0188a2b0e9a28341c9860507c20f7c1cf83bd1282277c4fd89ed13124344413881b0c56217c3af8a3288b70574301845a8c6b1c0425846038c0a1794415445b806229bc0f1860d02ba2c341cf80311d2a267c59c44598bde2ce21cec07b2d0615ba1b0c07b24f90ace111833080631a4c15989cf08b60e740188b5906c229a2018c459073a116c4e786030d26226431a8a7d0bf2441c84780ab0222256c1ed83e107be00c231ac9cf0d260f0ca0a86930c060e744e788990e5a295c4b6885914ba29dc37c893f0f4e2dec5244459873a116c4e788990e5a15cc22c8577165e228c52b4459873a116c4e782b316b2228c534439d88b6273c34988990566218c5ac8615078611642b9863516f640c42fb8ac5073a2cd48bf8a9688b3218c22d82b316b224ec44c85ed07b60f843cb845892771a4c44c82b302462dec562445990c60acc349845b16b21cb4591860307b60f7449e845910b21b0c5ab48638d26) (q (ReplayFast.packedGroup 6 0x21440fe472d9086213c6db4715878621541ec47078c0e212c65146bf8bf22f02349c5892d3e29c233fd25b24aa1a7a31ac7d70cfd187eaf3881c8537186c41c87d1053514ee430896c8a231b4c4cc41fd9fa61d0c3e88ea303fa11c436687888a03214c93f445b842e406429d445987c6593a1f0c687095d0f7e0ac894c806316a40dd40098012078401843358f6619ba01dc61b11160a6c01d8838865f0cbc121833487bb200436681ef8f36053a0e2c3d710021b34af1814e829316ac1f495190f661a5440195790402153439b8a650dad00c601880090292077c5864149801217cc01881ef16ce183c00483e107be05244a089e313f60b245af88412036496c0e24149806207bc0a48b6687b7121c96842f1878e1f8c41e41278b2e049a0f7c03103de2c340ef800883df00c442a83c3276212aa0e2ca9d05722ac2093c5fb0389004e21084872a590026018801314de00242b983e107be049c5a485eb03de2d4c2bb85790c1a2ca4515894313c60bc45b38501107e226c24b8ae515960b6c1d1813b0cea06e40df903502d2030c04942f187be0f840188013024e2d240f78b530c1a24ac45c80090af228ac2bb8b2914de15cc2668b0d08b20f6c4268b5f0da6203c572890701be026c17880fc87b71164018801314de049c5a4800903de2d4c2bc8a2b099a2c341ef83e10bd618344a189e30aee2ca42b983db07ba125ca908acb0f3a144409d880920e2118483b44598062004c5378127169200240f78b530af228ac2668b0d07be0f842f5860d1286278c41f8851092e58ac5af8acb0df21bec09d8b3901b62a720f7c031002607bc515845908b62d9a06bc5ff01ad116600980310012049c5a481ef145616145948459107e15cc1f083df0c1e0ef449589f50c0507be22c883f0062004c0938b490bd629bc004857303de2d9c0a489e3092e187a0f7c459107e00c40098127169228e458683af071a18d4565849703de27ba31ac031002629bc00485730e7511660188013024e2d2453780090ae61164515850116ce28e428488970f8e2c341e48ae516be2ac4426963f0c3f1cec56545018062004c0938b490bd600242b983e107be183c0a4892b13c627d42808b0d071a211440c92b50f3a1ee4401450187be0f840188013024e2d24307892b13ea29bc30f941488b3004c0188127169229bc1f083df08b22b2c1d1850116ce183c49589f503c62c341ec861f87820b24558962316bd1406018801308b728e40f18b0c88b317ac01883db07c204743d3845b0a36257c0a48b6714721f1c586884d16bd035e0e084870c2e24b406b85dd01d203b4281803282930f841ef89a0824f0524009803114de17f428081e30062004c5158031002629bc0e983671b7e4d845868eeb05e22ce422c860d0c1e049c5a98b67107e1422280d08f16190bc60558031002629bc1ed83e107be03440678b3908b218d20a4c2f1015600c40098a6f027a28ac0a485fd07b60f841ef81e3161a12ac88b80d116ce2a7459c84590c1e24ca255c85510b20a92178c031002629bc2fe82f124e22c32178c031002629bc09e894480271794178801310550bc600982f114fa186c004857303ce29441e18a3910aa01749668a69053615d401d8a6285e3004c30382f114ee0f841ef891103ce27d4528901b10bd0bc600982c903ce2942052c4fb125a121c94080a525a10b167a882c70dad03161ff95d50985004e0048013018a189c162839f0c4a079451d8a3910aa289c8688a0f02f6059486142c583ca1a4a062c0130bca00241f083df0c3e4f3416286270bca03149b081d3027a0e1440c879d29c2079c57c8b05293e15ec57840c5858a079c06242c58c4a189c30f85e507b60f841ef84930a021cb437686f90e9a1c1c4a18949095602ac6df867501761afc17882c50aea125c5628a7f0a120e94a8747078c3e18942f283db07c20f7c38380ab15b212aa178c2f1092e1c52383c61f0c4e18943a685e50e5a1be428083db1b7e19d435f82c5092e1c548e542c59b7e2a545a782c50e0d1d362f283e107be4f3238ac85115a11afe5a88ad3154e0e94a0d845b87b60f843d3849725e2146a178c851169d031622d80c50c1218642f283db07c20f7c51c8aff15f217fc918900515122af44a187d9072e1e9c4af89e30a362064088883f05e248ba062c45b0ae62d0c58c8b510bfe58b49398581211e0314597812d0c93024c9ef803288b71afc2668b590aea2d42009c00908b6004c3a686490aea15f442186070bca189438a81e710751c569b087150f1a1e04396483b95fe2be4942850115111e369b087150a020b1454a46498aea15f44218a23143a189428086488e9b004c2ba857d281603440f38aff1b7e2852009c74d00262cd23a6c6070bca0f841ef93cd108618942808a97074a17941ed83df0e9a12ac055865d039e17f45a38583092e289c09d8ac48e9b179430383e107be2b62396c3db07c20f7c8d846bf960a15d457f445b88b6210c30385e507c20f7c35f81d329c20e143ce93cd10311afe22d80090e5a1afa39dc13b05ba19d41f1816f011e06da396c5811086181c2f285730c4a018404d872d0e7604ec16e8675036e05bc1f1473b9086181c2f283e107be250c4f1849703ce2af2396c3e107be502cb3e894307b60f7c4a489e3092e2b0425486f905922b4235fc0090c0e) (ReplayFast.packedGroup 6 0x5adc9388a8f08852afe4218607157e0eec30381e5155e070455a807d158a138403082c3138a278c45b9233104e209438e87b90bb208da562cab503ca0eec3038aaf0c3a2b0c4e28b9713c61ddc9198573104a1ee4246860321212b0e161807c9583178c4a8891728412abe55a81e513ae2abc30381e1170a2afe2728abd8df23a3255dc3930b252ae60f08b74956f16045734ab5859201f211bc61708425544a819319046d2ace12c8ab1840a2caa557c1e1170d08de2e980df2c9208da555c4e10c552aa6421884b1a592a9e4258de4954b156c9c54a4186a60aca515c0ab2d6d288e3f093be94331c74a8149c5a8062e5a3abc7570b0e160c683444388862f942c08bf490d713842728dd4901b2f941f68bf4847308e42b3477b8b3a11aa2c9c8412cc901ce3bd8072814b164c052467f909a19fa062c5fb0189116600d845887e721341f944b5a6e612d23d4c3a11455052642881488de70efc37947398b3a1ce227ec80d09f91a9e2bc86a68e832914961439d88c60e7238ac85110d518861cd8714845f0f14117455d8bea1ea203ec1e700f905ce39f87dd084e45ba03ec07d03ca2f3a03ec17300fa140e270806080fb07940b9807d0c5218845ce8bcf15422f641dc8a1913ea48d4a0189c480fb185c210859d2c4e1f6439c8741275a1574281955100fa1d245118a41154703a40194aa1979e13945eb4a9d9086367a54bc8431b610fce37c962a87e30fcc1f888749523500c6504a8f8b8a5542540c8431a0505ce0f3817294eb0d2c167922c91470e2497445bd871a228a0b9c1e51c222f3c5ce83b90c122a440b98bd914ea16f45478bd694eb2a0424687e1177d16f654886090b7a27161638b8c8b7b1ddc4e284f282e7182454885e30c2e1f643e3848d17ae2f4437c8a75171a0e9488b80cf0b86073c0888a970c562b9c4c58baf129625840b98a510b3a2f341f685bd0a2d2a5e2b987392b3529d63bb8a950ae6566c38e8739084229d254ac39724712a46421884b17b21f1c5eb4a8f8df24ada546c71d151311fc26d446b88d61f742ae4a8784623d42541c3a3028a073a540c3b315c626145c68baf04b2500c1cb931e94ff1be466d4a778f961ec40a744b5a65612d22b1c56314ee5a5253ed4f52a9529de2b19602818753cc17080c288d710844ea84210c2e540c333912108d526864d090b094eb174ca964a6f87ce3ed2534c5c126e9298e30c951e94c307945f74a5d82524e5a4a4d04b2ae515a613180a8824f185c0934239847215a2333c421124919964218dee88f306fc29984788353002c0d48f79047a452a0d4c2470351124624886670cc9082610489490922297411d8f670a1a3dc252ecf610a1a3d524a4c2470482439486e850d21ad082610489490cce08f47e74949a2aa45342869146894f1f74253458f8b1e24de49b82430492439a36cc6d912923e141229158926f24dc89d49538c9e254a039d32b00e5295e06a81bc919b070c46649d38ac636049ca82310d7a274a297d1270a5d1d5e5d18581173d12463338f6a818709940198491018511ae235875694a3170c467929d0acd17662ec955100ed030e01980c30151293ea15961c949b210c6d44a4b9086350a524c45708963e22522c84f1086212c6de4a439ade35b41f68d6a948311cc028847a947f0cb421389b294431ec436688088d234d54969431388161a4418947b58f6a28823adc4fb0ace02149b645e78bce178462544018b3a185c21086d30802004a2ead2090eb6483a204c16b02de03542ea961281b328a406c84d3098a2994204814e9477016c0aa4571837e14cc40240c78ae2031c0194295a02e4f5414a47e78d0e104a1f0c4212aa254541f0847a82e70f1c3f383a50382556439983f904c605d40b98032946728cc5c748cf8b86233a519d39929c128ae1bc947694531c3c384814e8ae315c40194a27891607524a4c9490db113b6514830709da46ea512c3b107765202511c6cb0da2053a221c5870b06372a21ac4430869288620296368ae317549874237846e15c250ec3510446451a503c17112b103560b78a068187030c06a4a1b9b42125c69c4a198b3a180a50bc06109ce4b2a50ac35d053d283e27d85fb1495283627092ca940f05ac0194a0182d604b40dc46498b3e19224ffc58113bf48cc301806093b30e4cb31856093af210c4258c00939f0d3c50b49c593c615ccacd89ada466180a4d5c023002e054a4d0c18520cd0e2e078803281ab0354019420d87160e1c619420b8416083443a499f8e3a190a035c803006e01ac40449818a6611f24bfc5a5008d25f61d2965092f74cdc4c749778e4e03924b8c56124ce125a4adc8f5126521d643a893292930934adf428985020a241c149478df21bec661494582720354046493f821225da28fc0770a3d227e2f5962a8f9b1f344c0889e927b07fc4034009801226b2089c009022507d600481f48f8300243e0486f801221ba00ac009002921e60048878927700244bd4933801225fa460c00927091936004864c913f00244be4875801221d228fc51f0089226e9d393d5252122362f587a72c39222e296934890c71eb43d8832c90bf0f1c4d54859a402437c8e2483b90da2782415c3ff0b4e1ae2175d23505d64b9a407c84b0fc7213c6da479b859e3db23c6c3bb2cb51e06421884b1be91d3606f8aee83fb))) (q (ReplayFast.packedGroup 6 0x4e1c3578bcf16f20e644908bd90c1e164c15d8b9c92431abc5e786f90c2a214c89f8bd110f62efc5e79349161a1e2c5e9817b00c2059427183ed2182398485946afa70e2484426838d270e17bc37c944113c648cc544884d03be2e1c3578cef10752a261c6884d288227bc48f938710f6144c15d883b06a24ba2490c1df16f9245e0ef8b869077077c5b9451383be2dda280c3310a262fb45e78b91071a1bec42681df16fa17e441d8ba1109a184c28080ef126a2c945f78be717d2183c2f584f7096e2a3467b483b8df6184c49a93eb17ce2fbc2f5855d8e4e12da289c3310a2615745eb8b970e662ea42fc94510bf21c041c685ef2806278c309850101de24d45928c0117e62fe430784b709ee1c7454489428abb0cc428986f90aba2e345ce883b16f202d41cb85ef0c261404077893517b22c2c5e884b728061c744f5852d09b6253c56e847f124120ee2898b9d171a1be432885f928a20e5ca0189eb129e17e42f78613107603bc56e8935096e01845e8871d09c60fb426d847f0951157619885130aba17bc37c81df16e61abe426838d0c2614040778935170e2dfc30784b70e3a14b426d8b2508fe1abc5c0455d86621be42ae46af89ee33da2aec5ef07e621342fc89eb11022b7429fc06109c61aba289c51307762c1c29f8bd7172e1ccc4e2838d0e02096459585bd13c627ac48582e911c62eec69b87c88a7f17bc37c87270aba14fc5c6455d8e4e1be42f78b048a2719442898c0127da1cca289c5ef0df22c6c5c68bd9072e09649f68b79016a5024ac688e511c61e74441891713d6072c92d8111107e15745e8878b0a26018427184ac96371be41c6884d1636077c5c38853241e1e2c49c4b1b8df220ee2fc861315ba4fac49a8061101a138c33d91c9015620ea551c16521a51cce5eb81df17090cc619882c90e650cc619882c70e650f46428943886632f543998aa3108a2ffca498beb0e662e545ea8aa3107e21145ff941f178e0f440cf838d174e096411188f3059a0b3c5dc874307462e9ca0f8bc704b21c041c6837d17ee0cc446e89e304ee544c915433184462404a86833095472fac5ca87010bde2f541c683af033e1ccc58d8bff096e1c745514b1b97d62e5438085ef17aa0e3440d89ef123e0ebc1e98b1b283e549258dcbeb172a2f540cf873316362ffc38085ef071a12dc38e83af15472a8c1608ba695471c042f7838d103627bc48f83d313d6238c4f182590f922cac48580ab05d22ee41d18a83039e4c44099852d01da2a8a58dc8510e671ccc1618733057a2e545fe8ba717d61bf43998b1b17fe1c9c2f78397108212da58dc62110aa0a92399c73305762c6a399cbd517fa2e9c58d8beb0e662ffc0cf87271092445c2ef86f9160b0e3425b4733974e067c5ea838d25822fac58289ef123e4ba44f188e7163607041d291170b8254941c683ad078e1f6c41e871d06be245412b873306aa2ee258dcbd517fa2fac5ca86fd16362c845ff88490762067c0e0860f160a194443289e313de3c6c919891f276e1a7c3dc83552a4a08d45dc83a315892c8658d8b9517fa2fac37e8b1fa8c21aac18a87db0ca22fdca9290aa96372e9c5ea8b9507122ff45f5819f16362c645ff4b1b972a2e9c12c8bd5075a0e245fe8beb0dfa4b045828651165616f44f1890b04060ba41668bb907460c343d887ad16362f1c18e80350fd62c760ab820096371f6c1d54b198c1e164a58bc5f50a712c5608887509627166438b4b1187464f3c09983e3262118d642b873d0c692c3e2ce856a9253037c494444da38e47fc2268fa295ef0eec57b4b0d8b3218e2585cb0717b221346004b07908221145eb4b0597fa2f54581c5ef07e52c06427884b1b4d2bfe475890514812bf69528a6095f71bec043933707e9071642881c495f3499c0434af78e4e504a1e7d20d02be0f3a579c84b18a12bc611593228ab34d0c2ac94cf0ced2b561cd90d091a7210c63e474587861f6cafa90d08b6b16d485e86d32a161d0c7e981fd06e21e243f795828b6b26140308a470b6a0fb485a42adaa160d9c3a184d926320ab20e2c2db078e1f6ca7388d30e8a1cdc39e81c50b6a2b52575c15f0f86497a574c41512492b963d3962495c3544474442818502150a3a8c387040a1d441b182fa82a74c8cafe8152879f1f0c1e74adf8b1229c404181788207040c1f84ad9aaaa262256bd40318112b56403834506861b1ca664ad380fa2b4c0f281e7179d2b362738d948ab715942ad87fe87830444a06407d83ca01f40f38acd15aa20fc1e08bd7108e157c5ec43c180fa0f0441f850913ad2b5603e9461159a079c0f2807d0c3a2b4c550caa117ae219437c82bb0ca2483a569c2bd00f92b465578c84959f213c5ec4acd858201f2565c84f15692b26421884f196d2b161e292fe9587219490749219242018255fc0e701d600ca55ac84318a52abe38e8a8f81de540a221c4e50eed01f603e8a39088529861d98d4c8887110c5308a8f03ca2e82530c44314c12a3e0f2844300fa2ad45f685610eaf27d491a8087091b0b0c5c84443888612340f28baa891b110c0f281e116e60ef455a8a8f108e13943038ac31712021c3bb89e30ae648cc95a87b9091a180c3ab4a8f83ca2ea2221c1e5156a275c55a81e5157e30042728609155e01f45618b9904b22a5404387770e3a27ac471898f0156) (q (ReplayFast.packedGroup 6 0xec4923432382e25512148c001037900a617b869f1b760a44014430989a603f2148cdb90df2175c15d8cff0ae235cc11187b71eae313c14886690a0a080401a952f0612026c6cd84e322d10c268a8920306460a2c8518fe30392416c1848143035e45f46d680bb22e214348af45058c9e53c4a74821304661ea407d920285230e847ab82bb0c36202c148828d04c6546430088a50e22198432c86e30e9208cc2ee8f052a323d44a3a85b32aa206f4a918504914b193ca74868304661b7c0478f508f6f0aec67f8d73044634fcae88393059e1edc8a888f31b024e54813829923591ede6b98d3f059e0e4cae88db9057633fc111861b05220a3413189210e22198432c87490466454c4798299204203b407c846f114a3d446d687b70c8e5a8c104492199fe35cc111864f0d0608cc8a78f510d86026c6cd47d784c603522b8c2bb0c3636e437c87db283e287c1fc883f0e3a34fc1c99605247227ac27188811b361dac04d85b30d8215c423e46eb81ee14b2334c2650dd500a66dd8db919661bf432885ef1242523c0148c4f10760f241cb87550d5649fc13487d70fe61fac100883f103627ac4f688e31106072c08883f5037e34fc047953f299219a2014c3970bde36e437e8d73076a5184355927f1b661ee43f887f30fd620fc0b28029103634fcae889e3059e46a4480832e932316ac6df813d113206e2490cdb919fe24846b98991107e0ecc6598259072e17bc37e8a75189e20ec4c7958d1f762374472879d059a0b3c47388831a7e072c088830f06ce538c38e8a6094eb0e5c2f786fd14ea34fc33a80ab2b1a2ca67dd879d059a4d9a53ac3970dfa0b3c7dd8915015627bc6df95850f4e36b24c8c3b3196609641cb85ef0dfa206c4f189eb11c65024055883b0cea476c69f4921996633fc12c8db9072e17bc37e83c70772186c3ed941f143e20fc38e881b13c6239c1af890a8d3f0bdc34f892113221be46fb499185761be453a881114ea20fc5948d8f1a522c341118351222e0e947ab80cf039e17046b28111059e264447b890121f21ee4b2c8a5894eb2ca46c785ef14ea2c32594d4eb1a520eb45868b2395c63d5c6f58d65145b0d54316492192421d0415d838d1bee51044f7891f1a560eb45168b2183be31ea516cf57003e359a490c92114592c6e2d586229627362c3884a2d962620fc2f7941f1b1e2c341c68ae3074a3d5c0678deb1aca073c3d38111145a2072589c5ef16260aec6944b13871a0eb49e283551aca3d5c586c1df18f129d657183a51eae033c6f58a751ac9248615d892096170e341d793c503be5902582c3af03be007c61a4921909a0ebc1c685ef278a077c49095d11eae5902490c38d0fb62c141aa892118692c163ed944113d6220488b83a502ee033c2e081cf143e1c7491c876b09c61b0403085b31302201250fc3c72c211a7e17b94bb0d3e37dc3a0838d0bde51044f7891f071a0ebc0ef93c5003e31ec1a88d67154636423e4c259075a17bc1c485bd2c562cac0ef89e313d631e448588e305d21f245178d648d3f0b2c93f883f29760ebc34f838d0bde58ac4f7891f160a287c653469f85ee0b2c58294bb107e0ebc35587f30fd617bcb1589ef03be247c34f95d12c8200a633a80292cfa564405e8b07811e00ca582d48f05952a8e16d95c69513026c2d9967c946f58ac4f7891f143d28be05586749243186c1fc46778cea226433b483d8b56026c92543f9878e4a9c1fc94cf10791f5604d87d48bb716cc2ed48e189c653fa378d5090dbf04bc09f803284c7098c9f0425f89021c84378825f0dbd20ee65980b5189d20360b2865121a518c67c6824722050bde17982c905ed0cc60ec90c085ef0bdc17983310a03218458642f785e60b0c17b44b387260e645ba42f785ee0bcc198886126760184a139349284a194431c89210ae6037c07784b317da2e445be85bf174112ce2598a2f17f22e5c5c28ba917e60ef412c83ed0be112ce37c84e31082483a17bc2f305860bcc198933b00c2218499d8613284e4d24a1286510c72248406f80ef05ee2fbc5c88b7d174212cc31095f3072a096438e8bb324a22f0a17bc57305ee2e1c51b8bfb17322fd45d5880d077220ea17bc8c30c4257cc18a87ef02a20bdc5cb8b850a022fca17bc4e30df2466c860920b20f60bdc3184501a2fe2eea179c50106622c4c17946358e3a12da179c2f30662140431a8bd9058e2f4c38b85a317a24cc45bc8bcf171a0ef438d8bcd07da15cc42e8a112692248406f80ef173a20ee12c85f1a2fe1c0405a84f70c1a0e642f8958d04f63eec3cf88dd11c222dc4a18963120e076c241851702c2058c0908871002918d60fe933127821c6c31a80ed124112669bd849927990bce280833105e6077c9988b7c85e7140416382f28d5f14b493e892485e70cc417985008a271c04357940285e7184c42e871b27e21c5c9a494270ae616642e285df27ea20ec49080ed05e6144c0bd8635122e21145448060951b555ca014a8983be2a245b88b8121be1c0455146358c6a1d0c216931885e7018443d8917108a0bccb2e8a89908a077c3078b7117022dfc380940309ee0fb44f189eb2396250c47184990f910bce0ef8b7516e22e045bf82590b7a13dc59582f306fd2486296892524fa558403d80fc8d5f522c4f5450186621abc28047338c16164a357d3870e66) (ReplayFast.packedGroup 6 0x248a0a9c153149211320a9c44508a2114c7c6401d82a611a4014801d0f6e20b437c81950576442c370835921e506562348029105a1edc37c819502a60074014818106b20b2c7f383a515c6073c32f89ab255a480c89c84a32335062e3db86f91059054e23480290cba0d6415d8181003a06541d28ae3039e26ac3db882d0df246a47f386c300c220c40c580971faa08c41e38152906300a41ac91a922a208fc879919b0556128e251918a905b078c6d247b783c636e2122d1a91efe09148a847198df2359221fcfa32b5610fc7ca4711ab723e8232ec46900521974a5d8181163d1b9637090f28d171a2c0c580608dc31ef40f182051965062e0c08f7f034a065c0c591a320c642ac2ce85a715e11a2e8d4919b08aa3dfa33ec08502f1198e11583468cbb0b2c234c4690f0e00743668b1d1fa514967a9843d21d511a600e874310a21e22048cda501221eda11ed47b14ba13620f8c2f90015053667f80c384b22caa050cc9b1aa2339c2de8d3e8123369409583af0c5a07c2026c097012200ca011c99d00150076376801d05760b1c147828d0052254c0c08359009a51d4341842f0e221b84011934306fa08cc5fb817b213e42b47e4908b047a3d0c07c84690141008e1638029057606043fe80c3255a008c00b8079139626ac571814c8187030c163802903021b92061c7fd0fe210bc163802906b2175c0c0852501f211a404b80910d16054499191170186233c5fb909f215a3f24050d00701424292292c2c700520d644e58491030205444d59117034a063c2e08f43143e4a1a061c3c7068e19f4061404d803a0aec16389530cba0134a0f8232809b197400e82c700520d641468181050a0a3c4058f510dca03e40ca9117039e17044d5804d2872198c99188cd0a4a20c43708b128a4b0df4292465d803a0b1c4a9802903021b9432e435986ae0d6469f46e595c6067a32ec2bb03020a3c32e92b913561a2e0e7819e8cbb06041468285051e202c7a880f9032a1ef40e7865d06ae26ac02685c30b8202743319323119a0f1c4168b0f0a4b012c5fb8525213d177687d91ab0b1e092c95c80791f09007632892dd0ef20b043c1878526120074a73837d2a4a08cc0bd8bf7213e422c292c23f21510be687882f921d501fe03f807901f9007632887850ef24b7400e852506fa16ac0df809b011e14c607c8a128a4b1944160877925ba539c11985250d164f6c38c45258ca24c243c287830ef220044048f5101f226e426c401d8ca21e143bc801d0f060b0496e880b15d604f41d384bf0b56201c404912705ca14c41eb85250c761b942ee883307052bae98492dd0ca22c1441b8aeb0d161fbc2974aeba9ce20241198aea960b4c2496e80f315d62024345852e95d706cc7a8419b82da05a40cd4a75964236ea437c90f10dd28de3058aea9267570c0da4921a4822982463c0c10281229686d958e85c30b84098938c90eb403c29347c981c6038443a47bd83c634fa3dbc1e305e50c168bb83051f611d763ae81ca8eab1d540d1818d1e951d567c0818b21591bc63788a6c8e5f1324a4e4723872a35e238fcd2b04463642371c83f05491b1601180172c611a7e91f89f88d03101c26144c9a1b64c24264467787a64ba41d88d2a8cdb0f1c4738967053e0884a3793e7254d19a630795f88a8b186c077866881af185c06881c1090e035c2a243ab9d820eaa334c7552751180604d94da86cb0b3c9288365104224147b643f381d21b7a19bc00b094a43ca014c2f700520cdc1f98d511eae04aa1f9cda5075e04ac6f0884d250a28b46eb43379b4a0ebc6f0884d071a331432894bb02560cdc43286691b060fcc3008d508cd336946f0884d025619a45518d508cd30d548d943379bc2369409583af29760cdc6c18cc507e63544426838d0c03494c2ef8a3687e721341c6834b0cfe18b41e98c651bae246c6df896f01560fd21afc38d06960bacb424337a91e0f1c6f08da5198a52ec68a812b0fb619dc6a8872f04b20ebc426838d05d623a448d835f07a63eec137943683e336fc6eb40f186a21412014c02901e236e417b83370c1e164c67f82bb01e200a46dc82f7066e207c3a086f9288227ac4718865196619440f8883b200209e407d8fbd048e46ca0f8c5ef0df20cdca2089eb0c1e164c25b87230e3e278c91992b5196633fc077903703b2434c58481c703e2231c1f98d73241a1ef46d989330b4219b4103873b043245021f9c6f9161205c444c8db31b7e19d43a387bb1b5a34fc6cd89330f4e081436183ed0d010cde1c98399072e34fc6278f57196506be1aa93c481e300a41d8881f0e820bdc30080f1057617bc1c694bb03be31e49e2835106aa363c5518d6481e30aec40f88650e821944a5d81df01e21b1407782690bde278c4f79037161648cc48f81d9256a2c1486987b9045e0db440188010b6606bcadd86d481e30ec41c685ef07e612dc9e289e30e3a48cc95a87b901e219d4375925281e357441168235078a03bc81b82b703b2434c44c817102d20cdc07887471a1e00cc26f813903a11806014881f0e820bdc3008d290cd22c341d88b228cd352ec3e48cd68c03183c40f8741059619a40ef86008cd3183c1d891171eae177c1c686f90b264f141aa8ce68cc303b40194601984a0e342c945718c1e0eec0b287c32b464c4c4fc8363247d047e08f835b0a0b)))) (q (q (ReplayFast.packedGroup 6 0x43ea048c35500920b1c1c682c1003a1c2c3c287790e0a12eca5583d3123648d4376862d276a02440a68ccb0187304c050c1e31dd62e52048c7850121012641f8049283e5742024c0a1107e012440882c119fe0b1c6598259071e08141dc80c30f3101260508811058e0e3400e86ed114a20fc160817d01e6060c0f48c1303160122079c6ed191a081407981e919e630940c5c3d101a24f5a0bec0a110221bb441f82c1003a0b1c0be8183172a0124a7383d10fb612fc39b877d0e7a172c9eb8a6907ba201c06685b32491012665382230e861e2436986c7046610cc8aa868f1e3201220c1d495040a007416388a5001609641d6838d0f320b3c3a1837d0f1221d487b86d31ea61fec6be845321dd05f6163838d003a1bb445282c1191a08140798cf3112e539c43a877d047903ce1d782cf0f32077c1388c2501a23f32050c2c1003a0b1c05095d106b20d54a738bd519661df43bc8205114a060a050c83f05820b1c1c980a1196633fc1028259077250dc061c2cf292a35ca050c83f003a0b1c061817d114a028407994e70efa08fc825819481e70b041638ca704461d0c3c491510d8e03ccaa040a1840a007416380a082fb20fc163801d0ef21c2c382814d040220dc1b38e950865053600e870b0ef21c1425d83ad040a09640a68e9506ce080441b414d872650dc16781df1881030e160801d058e323410280910143229487940918e0a0b043bc870b040220dc1b381df1d2a3092014c2eb12350076048801d029a00a416182bd193633146468cd719b20e4c58c40298142024400e802906b2030c6a88d3f1ace0e342f787192d0d030e048802906b20534050801d02fa0aeca5d8cc519b232cc1c980c282fb024401480a1003a062c0148359105a0e4c2f7881b13c627bc919891f0cee33fc6dc8cef1b7505360508091003a09b432894bb029a0af40be82171aa2339c6b28d67072e2bdca014217857a09b4a5d8651040a4504879835705ee060c3fb913d05da0e3c10b8d151bc2280c6f1421796561e9ca0182591a3a27ac694936111c659bc61241838496065453e852682fb403c87f910b0489053613694bb0ca200a443283592365030e2f796868143024400e883f054a1d02048c2c70122442c3be87830f0e0b04164814d01420d6406182f7047605f407d9139011e4ab47cd916d22c63f942508273198905f603288a12ae5028605091b321f6467c1028cc502fa128436986cd2d1e463a0a6c2c70122442c3c182c105920074aee95b706ca1b4c1028711001643cc251814d01f603e40258fcd29ea0cdc41682f2829b3d4c292808b0892114ca3d82f721d212442d58ada81230b241638091029a326c1aa8cb2829b0534164809106b20bdc047809b058e0b0417c80c304760924ae88089003a1c446a88d67268a17bc38094f5096e1c7418292dd0a6102460a680fb058e403c17c82c1059200740508831075e0e341e9891924660c2487d8fcd0f0a0cdc048414d85f20b0416482c703060d6417b80c304060924123957b1f6a51ec3c28195048e09247cc8fb504063e8cb3c8061086210e43188fa90ff216ac7d9864505ea3c741398c9a818705341aa8c9b1aa2030c6734183803a0b1c16082f90592028441883af071a0f4c48c9233061207c486d8219042e444c87f864f03061b6400b84e905e6198c030808b12473de47be84471ee9198e23e87f30b3a198a274d4f52b8a10b433980608307005c00d956d05e64d540c14309875e08146628cd9256a18b42f787b919964f440f1879d05ee16ac40241f185823d44a3d875921f643c47a9800b03e243ac3c28f2300d203dc7e6833709d10be616082c9058e1d6400e883f2bba56dc10283650e220c2480780f90096002c80587e105f2201ca3d8aa48e2308141c783551b4a33fc1dc82590e0250dc13b82ed11c65402184c01d058e0b241608365107e1c4486d93092032085c87f83090f12200400b82450fc2248a388c2c9003a0b1c160836512a60bccaee95b7040a1d647a8800b044251ec17c87111e464b74a7b4953abba56dc102883f29ea20cc86d9309042e43fcae28789002e0914491d27d0ce6128a419cf5121e23d4c005947b08aa59e4372c6e51b350d96ae88364906332cc102814c8e23007416482c1058e577441f87890e3a078c6598da519fe0e3c10283b904b2511c38090c8829b32cc0a68da48d17054c3884309803a20fc16387890d16436c9a0830908ed1a2e16482c700721a2c65987011b491a2e01c82c72b6a1c04ac44365abba0d941c6868a86cb32cc1c783648dcb21146e946e18036005c0bf468bab6a21146b38d2b1b221c7c12c8b8286cb32cc67f8dbb1a7e35cc1dc825906c91976a0483f519cd065e7bf819720c5128e65d87011b8108fe11f824b8496092411d9176849744d412190e0847f46a4879823f22a1007600e885509450916122824b048609347b7424ba2ee09047d84195832a092c12382491f61092e7bf824b2351128e00e82c9054906568799135049a3d7200ec195005200741ac865d00ce128c15d865129761b92251c01d032a128a32fc181033d19760ca802906b2007407d84a305761944a5d868a894700a40c082cb08d3033c0cf423d9ea21d0c11e4195803a03dc0ca86cd088b21443ca823184023f4a0cac851003a0b1c9a082c101f6525c3bc92dd29ce) (q (ReplayFast.packedGroup 6 0x2540478d9b018e1b0c10c95d11ae65294167822311e6095446a8a590eca0a648114219878e1f6c0d9c1692bf905f600481b30e8100fe1c987a70bd600fc27b85771a09047e43a80fc818b0e4c91a88ca8187169c1ff80c525a10286050801d0186077c9188c348187030c050801d03be30d406885ff03060d645dc8eeb2c5a03bc021928f0e8e4f52061c0a1003a030c64d92310142047a061c0a1075e030c1c680091aca1bec9e285eb02fa356210bd3e10cc203f2062c489098a56cc062418380120b2a0a6c2590df60244174826f282102861c380c3001200740c183af01420aec1aa8677123248cc0a6923114ea077c6778c2481430d5405041f787d64a3a050c1f7075e030c00e862d014107de00e80090186060c1d7814d059621941c3843306aa007c37d867f040a18b448d93c518da296c4b785df090e03bc3f683f501561cba0c1c3af003a07c406981f701860d54316923103be1f6c63685fb2bc60eaa050c1830142332a0c1c01d0bfe030c1c383d3123623e44b78009029a1bec0c1414d945a05320fbc38701860074ae883af07a618b448c890103e20aec91881df184a31046368223059e0cac0ac8165129a31ca0f8c009036700740c5c5450595060e0688b1503a105366f587b703be2ff47758c7881e717fc06b40c38186002400e884d19ae077ca5140c380121d0441f826d009349fc1654009801234fc0248d6707620b0467382c7268a326caee8ac7003a124c0a686ed0f061e1438580f3018635642f593c50f7a077c1248247177230d42978fb503661a3a061c009003a34fc0248d672bba0b1c9a2814d0dda1e143c180c3076205f41ac8bb90b5624f20bec01d278a17cc61a8eeb03c62ee20a6c043023f077c61a40f384b21d6437687790f061e14984817d286e44ec8a1800b0f1e19c4394872b0299030e163800919360b046738259268a0124aee8d671a7e0074ae88d3301e619dc28280df1232357c53d8228807f1e9ca62400980920b0400e82c70eb2124c0048cb3161233fc6dd8205071e0eec12c860f0186047c452800b09de010c4aa8c4f0be6067c01f95d10122089ca7a86f5015602b46d9863f121a58ec6d6403f803a012400482c719660814061849316120b0467f8dbb023e2294021819f00161d64879803f0dea1bfc6b9820504461e344fa88d7256a094412784550f81047e12c838f0eb21bb43bc8785261209dc8a188e30e521cac4f5811e818700240248dbb0c1e0b1c65982c119fe09641dd8205003a1d64249883f06ca030c1ac8bd529ea36cc43a8183114a002c0c5881310221bd4277804312aa313c11380ad01562434262863f07d636b409184f7208d062e0ca92031eba1b4ca3d86e5087a44520c1c38f0dda1e0c0ff8277286e201c47182ed0b5627aca628dac8187012416382c1001236ec3078cb319fe09641dd838f040a2c2400e87590926030c452800b21e6204437a86ff0f320b4c277895511820894395944711d623b446c89f904a21a7441440c380920b1c1608365001236ec6598205003a1de498481ff0ed90246a1b82ed02f90026024835505820b1c1c680910cee246c91a83af003a18b40048ccb03061bb49da80c28307010c219411f8dda4c2440b800b0f421e940a6400986aa01241d7809105820b1c1c68677123a236c48d896f1232239c00e87590926081400482592afe0bac05586ed0dea1bfc439811f03ee5884169814d89de255c49d411f844a0a7c34d8250807f0b0416394f5007d002608f835500920ebc04882c1058e0e3433b891b123248cc00e8493155a34ac95a8c850d46002437688a5040a0b040a694f503c62e9a0a6c355058e00fe43a90fb0f0e07c2004d23511f225bc1aa82eb0ea2197440b93b504ba096c01f8009112a02e208fc35500920ebc048862d05820b1c1c68677123248cc00e814d19b2329c0f18ccb023e32145ca8cd10e3a1764093414d86aa01241d780910c5a0b041c68677123625bc48c801d040a05340c1820511ce0964abf80ab27ae062c1118a612a0a0a720c5c63f1b0d060e33b891b11f234ac6798d1d059e047c17e85fb05f657bc691414d858e1e1480e409180920b1cadb820505820d9441f8355108a05340489601030502461aa8049058e0b041b295b7040a2114048883f029a1e2438e8d2b04b20ebc1c6887503160884094829f11d225bca2f957e83170b041aa8049058e56dc102814d06ca2114048801d114a21d47a8418383c62ffa0a6c01d058e01241608365108a0244452800b0da61b1c0f186e517fe53d443a90f31ea61494408844908a651ec21690f721d24de4248409180920b1c16087832612078c5ff94f510ea20ca024c851003a01241608ce70e9a0b1c64d8091292a03ce12c8d3f075a574469988a304465132048d41f003a012404895d101e61d0c1608ce71a66088c1638c9b0f120df436986c71abe3524119816522a2452c84f881104e65a4c8aa8fdf22921fec07d843d08723daa079c2c119ce34cc111801d058e024445287430f121b1c11990d481231c2c382823080930124160801d058e02446598cff040a09641dc814d10a203ca0bed5a904ed03cea4a95d101e505361c786ed0ef21e143858705286e12ecaf5409190a252540488355058e0124160801d295618b407982051996078c5ca8eeb086503ce00e82c7114a) (ReplayFast.packedGroup 6 0xfe62728acc87bf185c9ad40db8296079c66e80db059233a206dc14b03ce337406d81e118324d8467183df19ca15d4a058ce10c120b0c1ee8c7e87bf052c0f38cdd0592052c0f08c1903ce337467483df108e133467543df8296079c66e81e11832036c2d083df019e05dc4a287d703790f7e0a580db03c230640f38cdd099a33ac1de85a119d2502c670936119c6182463f940307c2277c4f1414b81b60f7c16183df0c420b2455481e10c12179451a814b1806309c6148c21072e1bec04383bd07c212dc4f180610e3a22dc91989670b66026c0de81590c06076c61180df13861f920a5ca3507be18841648aa90c121794802813b06c62a8c3ea806107f215ec0a58403191e537c68b44038af6179427383590c562b64640414b955234b468c886b02950fe66458d251a360f862c0835887bf0f7c0f381e11a06306c7ab900506c62a8c6418cf919fa060c67643df8c12079c0f08c1b07463b247ab900506c633ec6418cf919fa15d41ee8d012a560dc4ae043dd9096110a13fc7d90ada201413f88cf098e1304acf96a687a3100c01943c781360f821d5c7e708f50e4638a836506fa1cdc53b43658b423a7a1b1c5a10e750d662f2808709ce4a8219bc0fb2b8206d426e8774847f026c11f892d0b3e0cae09f829181d20a42184d5c3249508fe2cf862281b708fc0f28b9a81af035c06d423f861208fc0f28843066d08fe18482c903ca2ea4304832b15a62e8427281e116e6261411f877705862e2219bc62117550cae0f281e128162dca184c1e503ce2e720e2c851112e0712182c6ed12050afe15f85ae860300ac0cf414b8c0a32440a58d2085f33274a018d5285eb210c6b442f3934206740c8904085e33d3c7c281871e81052e2ba814a85d71ec425742e98d861dc2155c3bb18a2302495f8c488547218ca6142a19312262c9199235241a2a446b642738aea15ec6cb42718d6a26ca137cb8d010e2f5a12ace7500ee02960528a3c84a315f42ba8bf4847b39d411e85d8849f30cc2ba8c308497181c6a2411f946a0e8408f423f847e15f42c18d1a847f2e8c2ba8ba4847b1cfc24384fd065a07ac202957484771584533920d18e908a626f8b10844f1f0c906896b1d11060e27992671391047e2d587b32c724b3c404880305be5762089c7db07f1031e1c783b90299028630781650f864ee2048c2cf076658842654051837e087c4044039873e4a6200ed58b04ed002600e80090586502c15e82c9018e00e46b28c9b186a339c2df8d668073031c0288009057a0074a0582c30122121c01c8c8d182617cc66c83930e4e33bc25b89f50dda22b491a849719960c0c2d592ab015603ec3ae40398122031c0288009057a0074a05803903060144048801d0012502c15e80c70072496c4f588e313d223ec2f986fb071e0b0c69582050cba16dc25b80ab04ae0d8c38e93e1014203e407681dd03922e9c180846f0f4e3472050c487201214b439740398df6309463d83b904b2183c3938039104d024600e80092816031c02882c9057a0b0c2498b5b19ae58d46948c791bee0e3c12c83b90be6183c08980df01f203dc07680e901ca0284394872b09de255408f8091130e089c37f846f015a23046f5890d05a613e4295411f890e335c1c79635023e37ac2fd83db08de13246e88bfd01163d4a08fc4970f4e048c4f241138c1e124c11480e301c2044c07e811f2012185cade932b02fa4cf42b784c482270e3c05593412afe002c47284ef1106257408981ca84530964072871d2012047c0559341044e402a0c1c39104b2496c10286fb24b9031e25580088143002c984887280a3002416486e2808b16cc0888622807308f44fa4009814234fc0048db9003a031c0c182bb01a633fc1dc805101be48c462785f300721bb44628903125e0fac6d684970f4e048c4f189e9116e48cc4b18cef0a3614746dd85b909ee15cc0ed8db302b21f644674039814200740048db91a7e031c0c182bb19fe014406f80f92462313c1dc85d7276a278c4f5923311ce22046778dbb1016186c0228dad00721c7415182a10ed60d8c12193f88073028400e818300a203e40048db9018e0aec67f80df2462313c9da89e3246633bc6dd861b14ba121c26a8229118a0aac323803884532994146870f04523bbc7a842298c3610842118db3029e0bc4114404581a617ec4818045251e0a1427f8407042d01460508183003a034c69f80091b7208ec376848704c6240c49780fd118a4f5c26b8dad073a171c2e480510a4201ec2318e850f4e02746cd80d50d86432c0ec9032847702840c1801d2462313c15d8cff01a6031c0048db9276a278c4f59233110233bc6dd861b27521c743b586c3033e1d1c6cd41f1920613f45144183830603bc00e80a1001236e469f80c7196607c437d80ab01a208ec1fa41f1818e028469f8cb30306081400481f110ca296c6dc86fb003a047c07e900f203e45040ec909d090e1fb430b900909ae4f8ca35855a847b0e4cb0c423b989e08c647189eb24b505f624385fb25564c9494740c7814205f400e9231189e0aec67f83b900121d0441f8d3f033e031c06f941f2ba235cc11482cf044636cc1be871d14b20a8447b88eb14a624146d683df065508a61dc8d3f2ba235cc167822302ca4e6c48340c78012028415d8cff003a034c3a08d3f072636e407e87470112))) (q (ReplayFast.packedGroup 6 0x89c60345bf838613fc184422782ca089a2dcca1913e116de0438c508b6b21542ac459f810e299a2c1c851289d15f653f8cc88adf333c2ba8cd48adb32bc2ba8cb08aaf1b4c2ab455d8da6026c2abc4212cf114c66d185751b4114be3f08a0686831f2c3ec873529b20d021f3c3e714de3e121f3c3e72bae43ea1f3c24707ce44ea133c84f152d030613380e709160304054452b890e5282293c84f15391496003830c8a43210c567447387fe11ca287c43d23d90bce07d888685e30bcc17844fdab960c42128c6852985019636c889300c901360be80db009a0b2402681e10c4207941288b87170a211ca9c89f5246a021c1618b7084a3013431081e50c0a2614a0589d709fa18942ba825117ce2af45f944fd809a07942f2862113ae26141dc860509fa143c31584e517e618142f2862b09ca0e6c27b82c3138a2e5c4f189e904b20e5c380894312c6126424a811100d1143e31089d71312262c91992350a1e54e416189c48a1f502c310898518020b0c23c44fda816275c5f78bed0eae54e2278c41b039d01360f286050a8218747088301074626142f281e7179e07345e884f7009a13c441f862910862f640e2817b177e05942da44f18c0a0794708861d060217940f38bcf0a8226140e68bd109ee01341638b8d04b20e5ca0187770e0227ac24c88e304f501360f3898517a20e8c1258bd709ca0f743158b8d1316033c4b081cf022204cc28b826307da106c27880ed009a03f2263c6530c9e1fa223cc60517de09441ee8b98866f17ec24380ed01d20f9434080328613202c30d88d08497213c4258bd6842707940f08b8082fb0c8416480250642036c16181e103ca0ee41cd824b042605f46698c75200a04ec33a8ddd01560f420bec1e503c2092c109830918221794310817c861319d406480bd24a604ec1cd833684970ee45c98bf91702502c5f4884b049618845fd4213907e4ec41e1878082fb108c63b407d82fa136a012c32101b6009416482c3092601f41b181e11472137c1dc86090736084c60a8c7d28060e5c12c89e313da242c9198951059a0c246378a0d00c2167c3014213892601f41b181e11472137c30485e30b4228d423c8c17181e1be42b089f513f648d44a88815141a1e74109806088f31394249807d06c6078426f83b90c12092c27c80610976026c21082130d8211e21e8c259047f500c1cb870100d1009619080db004a0b240f0823f107e4ec41e184e9200a137a11fc1e1147208fc1b18c6718d233bc4fa9235010e0b0c606423f8586401450781e10c120f4460a8c17181e33bc4fd8951047e285a1e8d005141e078416e8609047e0184a7a84f909fa299c263871d07a2402227ec60909ce062227ccc7d07c231c2274c843154d137e42588d289af03a400040a5a7c20352012c32101b6009416481e51472275a012c2c903ca2b4ca0581e114722e1c087872719de27e4440802516fe029403084e705d100960f28ad32816078451c8b87021e33bc4fd895113f223b43048a1715a6502c08781e503c22e1c49680df004a009e16180268997212c33244c9987e301c53383e118790c262cb81430611131e1dd89211415130636184bb90fa021a250c6c70efa1e0c4ca814e88130254583436584b225ec043432181b6102401881e71b4610141dc81e1189a0e8c09d8f570cea32c40558259072e1c040348b29245501a64f189eb1216238c16694d104f901560f28be88063102406c80db03ce2b4c2d0836500620d8c0f08ab480632b4c2d0836500d20c8401882c7077218240f080f51896314c56b805513fe278a217c9eb0833238ca0440318f6615340a186d3013600c4a7685652cf501a65698363298d0156a638777009e2b4c0c0842f0b3e026c210802123e212847d7806908324bdc02a44a18842167c04d847b1ff6545436794a68813102425044a390a2121c57787430c363f4c75180ed09aa1f4428884a28813036430e8409107e07840f3802b06020e4455a44ab84b250ba251c1eb0f11118e2ff804301a2518a11ec617047a0e04093440981b2187418085a129ea1004030840910c61dfc01b44098c2e0b749d483d1a59203a436f84092ad90d963e588510fb21c541be873714ee053c36687fe85d7167c1e840d981b2212c3f1883f0f960bac427846285d72b4c522837d05d60d9206cc0d90946079c6da44a381b2036c25184ab08d7079c23544ab8c12079c6d184050bca13947ab86751d921be465880ab1b5609641cb87770cf61434ac644a381b212860f3802b08d707846264409812a00ca06cc0d903ce118c56983630811118e015840983c2314206cc1e701b10c861b18ad281b3036c30e860901b22b4c0f083630256139437c83211d1a314a190c61d15a60d8c09585a10f961f6441783c7187601842a6965d18960fb42c0918723a60c8453e915c84ff143c5454213884211ac04d847501da03a405d86df06210366304861d03c20c0401582dd0b42283c62583d100c2139c1f085810866481443287cb0b420b7423183a101b21d3c3a484af14ee28a410994d7081209fa06cc0d304c6121c80492c92a5a00cc21380d888c71f6440586170f961ecc27d8595032639d44c1875b0f6a3acc0a744438e4e155a211c6fb072e15721e3c5a10e72174c1e3440583ca2f4a201c0e909ad0f46210809b125a11d407680e907a1) (q (ReplayFast.packedGroup 6 0x139cace8061040a1d1c496901308d607641139093097230ea194c2cb03ce07846298c5118961824066827f0a8a531c2728ae70aea0ca21a5c2c128f50d0643c872b0e5219320c5c6250541013e0f3818b2c8e187421994c7068218240f082c11836033413f861d08660e3ca638573040a0d2c47289510c5616cc027434b84b255fc13b80ab094a03f4807800a868318240f08c510ae61394315898d11021bf43b986c32c850ca6a30846a83170ca4577818b06510cae91a85b68653079c066861d086609fcace820503c2314c62581e10ae61684235804b09ee089c07e8c3b09725a6c1bf4321819a0a8613f861d08665674b46427f83ce0784615422d845a0f140d98032847f16ac09e85fd269614dc3d7968e84771be4656421b84362b5ca0196050592305210dcc0d1892021c1648c668363314c9068c3a83070ca414e414b86961412081c71d138503962ba853481bb15d457340cd8bca000204bc0cd012e03f204cccb7054232c2038c35900c101961ee94c680c71b84ab0928b01b9014609f8099037d0086292958680030b9c30481e103ca079c00080e5004201345c68b79079200ac4c28ad3179e592c1ee952b17ad008607281e70c120084015898500a232bc6d0940306c62a244f68dab00c225442bd8aaa80a3008433a92530b8204ec072802b074600040f3860900c62a8c06480bd06c62a24030858107c2014430480651b4e13dc304940307ba278c45888b712ce241c0b280df15d21542032cdb507ba368a031c0210cea02ac92985c102762614072802b074600040f382e7150a32b455180c9017a0d8c6508cb10ada018c65a805190a2160cb2280512b81018e0b284f70c12139437c862b15823c5c4c4898b13da120c24088b712ce252ca2092e5120e3a242a888e1095a0d6c3cf80630f8a01bc08140518eea023c032402181ca00040f381e10c1218742198a35189600844288391189a15d402884a3030501462d9809b0da601442c5402183ce07840728a351896187421980010c12314404383e113c601844b385b3013606f40ac802106822b84626402183ce07840728a3518961874219860918a20f8403085b3013606fc088800105ce052c0be83b900e2008461d4183a98e013c3bb40e58c420002038c25909ee15d41f0808706ca0f744f189e913d6250c336896311c6028c390851703ae243c49389c6804318241f086308003079c0f2860905ce08ec00083a300562614010804d171a2f3c5ec8bd115a6398c202964b13c627a427b82270eee250c4b18bbf092a0b6c0778111206a570c07e40218002261411d802b03ce0084551836300e232bc6d08d6f030636aa038c001047600841b18aa3077a19d405592530b8a170409d802b0746079c173807101ca06c41138d6d07a24fd40a541b185ce4fd419040e580e2182430e88650ca203941508575044e18ac6ba84e51ad903966d18db50e020f74272827f210d01c665082271961008633a80ab0276261401583a303ce182465b8da91b622a8c1b194031aee36dc4f189ed076a05942ba84f7116e259c4a883d1047e076c3f28553141a096c35493b2800308ec0f381e105ce18740cf843318a60e5c1de8a351896086c0a5825908463144195846700e204bc09f800107ca023c076802100ca0884a3d84d90e3a1a7c64240018c3a067c09f812f0002023c443845d01d24f84a65848710c63c6429684c28003008407e821700ca03a400083732ccd01c630e819f03ce078451a8c4b05ce05f41138c3b08ce018416d8541029601c41b380e5097206e4aad81b10369039630e819f00c201c41b5836705b610cc12c860927c203940478095110e00cc18881b302d21fbc0dc40e5877a06d407e81591a1e037c0728a6d0e3a3b344d981ff27ad01c616d8a35061e0c2c4998863202e12e40b682b5110e1444010807088cf18740cf85b301361b4c35c9517085f51ec162421b8582086a195c61d033e079c0f08609298e2b5c4f189ed2466254495a8a0d0f7201842d9809b0da653b44c081be8437079c0f0823b0c3a067c51a8c4b08660e5c629860910ca314404386fb07c2278c25b806124661c742d9809b256a06fc3dc8a8f027e536410d8c4d0aea162a11dc2e7065608ec4c2839b0c120b9c09d82c9200a023405582bd15461f540a5817d00c20ee42bd842f001a22c41138ccd07a23762217c0ab085e37bc1b28cce885f02ac217825906ca08fc6f2442f8afa332466d8a0d08ce238211dc2e704760cae15e804c84770b240f082e7057a28d40a5823b18de303c2118c7084770b9c15e814b02fa28d41cd81e10c1215d427b823b05b60cac27c8259085e0e5c27989f512de48d4504881b0f3a1bb4a61830d0d2a080c2cfcc5b098913ce1cd83bf05b60b9c15e814b0772282c95a871d0f7216241a184b928f6533498c864f0cb224bcad994c2885f1464633839709e61c043bb8499085d146657c901a89f30e6c16d82e7057a05f427b857502960ee40f08609182a588c39389f513f61c1c4b08951181a18ac27380610b661f5404d8111037a145c28c84b907d61e74ac184c486570b9c15e814b146a305c63e84f906ca018405585b30faa026c1958746847715040f085d30c7e167c62289e3246608ea31fc1e10c12089c27c8c7d0c630184043836513c602ac45b86238e8e037c48345d3982e) (ReplayFast.packedGroup 6 0xda411f825d8fb64d0c3a2834302da270211fc6090026078409ecc31186e0f8461640c78bca002c06681e1187230dc04cc423057a036a037c7db10aa4d0c3a290d102da0da44e0834280271f542d9809b137606f4082817e8017079c0058609019a324c1908cad002601bc0dd8caf092e27b44a88a0d00c2026c2ab81e700161824009832100de06ec6578cad019a324c24b89ed12a22834030861d196a194437c84e508cd01be00581e7019a004c0378cb50132026c36995c521b6045c2b6813d0fa9026600581e700de32d46588609064232b42f180cd1926004c03084e10af62adc3158caf131204f44c881d3221e259c650809906ce08fc0b2885109ea172ca2b855280df002c0f38cb10c120c8465685e3019a324c00984e52c0a27b44a8862b0ada15ec09e8390809f026c022c6d32b89002e02780450aba01bc0098321008a06ec0f380c70c12033403084e10eee138469d85a1040a002c86d900f2216054a063c045009e01bca01870113d627b44a7895107ae15740304045809e004c03781e7019a500c38089eb129e0114063809b0da657141f590db022e189400584ad015636fc1028d3a822f026c36996790b660ca2063c609280627a447d806109c2031c3bb85730af636ac09e8991221e35c40558a8b022e0faca4640c789c234f4304857b0eed0116037940313da25444f5894f0e02013c0f380cd07ae018404d86d32b8a0fac86d80c7008a1894b4640458bc6011417040c781361b4cae290db2cf216cc69e8575065101e612c9444809f004c190804f0376079c0378701019a01e46a08daf0f4e500c4f489eb13da23ec4a7895107ae018404d8323022e35d203cc0130642013c0dd81e700de1c0432880cd0c3a1394a0189eb13da253c4a880c707ae01e2063cd3b280627ac471839709ca1c0430e820503ae48e467d871d0e6a2b0a03cc46700c1013e1908651002601bc0f380cd009e04f44c8910f01564d04063870100f235046ba825b869a081487940798c0a0f441ee404f83ce03340278079018f34f457d8db480f3079c06680791a762bec6d740798c0a079c03785e3019a15d427b80791a820fd4a0187771f8a278a027c1e700de1c041908651019a02ac0278dab1a7a36d430483e109ca01843a380ef19fa031c8cd404f8156079c037870106421944066861d0c0a096c69d8daf071e500c27283dd13c615ec45b806115861d1c30d80df120e48e40278d6e84b718140f3806f0bc603342ba84f700f235041c784990eed01e61ee806f819a079c190801300de168412d8d6d12ea0c8c500807914fa02541f1838a84b706ec69c8da1143604963d389e911f6045e1c7820505f901be0f383210bca004c30480cd1a72368c0378d6d1322368450d853101ca1e9c27b89e313d22b9c088896712c614541f587d500c210c43f2854f02b21ee40da834713360814807804b1142107a037c1e70642004c0668d39071e0b3c037813d221e02ac1a68afb1b4e0b04a188cf880df368c0b28d39059e0ed42f2838f0c122bd46d08a1b01ca13dc4f189ed024a045c4a088b712ce242c0ed87e504b60974037886e88cf2b0c1e3c6190b421084b1383c687ef023c2ed43f591fa500a1ebc4e10bc60fb450685bb095106ee09e8597171e443c02b80bd146603540dd43d18af62c6c03043918faa01821a5c3550ea10cae37d8de486530d2c89542fd869a0bf2190c19300250b863d3849725e21472150d30f160e03f20c9ce9506d61a3c096962d01a23bac9f082170126118a01bc3bd0772340a009c1e103ce302401b80ef183609640098c49019a2ac46154013802606c40f380cd185630241c7803701de306c12c8c53288a30ec06f82a10c4a03a407694f508d603e42378c4b092e13dc4f1837f116e0444a848a6c8027079c01b80df0c1203bc60d8c0918a209644bb8c530c360ee419084e700c20cac45c88e9266a1c74009846b120e064a11ec16905c106c63e384a2809f1c7450f4037809e00dc15581b103ce033430e843304fe531c11e81e11566306a11ec2c1006d06c601b81e7009e033430e843304fe0e3cace82050582078460d823d08d6012c07e80ab2afe237491981b10b5612e40de42ab8e8614b47e885ab10a2111436686e70f1101960b48032806f079c066861d086609fc0f0838f18a20194312803718360ee412c8391298e0aac629861b0b6e2a544f1871d12160b3c0c9ca1f187500de0328625019a00dca30832907ea11aa01bc61d072201943128573009e033419480610af611ac3288865032609a41eb8036865309fc30e832908650e461e8806583ce0784628861d0866182403282cb03ce078462880cd009e03042fd827f0c3a10cc24382a12b3a0814273806101360ffc2d4852b08ea11f47328a5f0d060e442e583f687eb15ec03043d18c4a0c821c8d281084a0502194c74726825a320c5c62f1319013e0f3818b03c2306c30e843304b2013ca6380cd156209fa0c5c2c10315013e066827f0c3a10cc0c5804f05421894ace820522660b043bf8787201213640258227a8f644aa0c5c1e10652079c1de8c511896181c066827f0c3a10cc2f3818b298e1bf427282270b0215d403085b908d5089e62884e50dfa18ac4c5898d12de22041fa877301561b0c3a38060831703340c581e718a2312c19480cd04fe1874219804f0642))))) (q (q (q (ReplayFast.packedGroup 6 0x33401190db2226406403a4023819a002c0099361024a081430480c718fa0ef4011925926c216ac102838f014644cc8778c670fee0d348988a6705da4d8411e87f70b560af4613807304b250dc19b86ed09b2191ca4440238016004c9b080cd024a16ac063820500460af4613402380ee09645958c67024e31d4011857b133626d2092cc37185a031e27384c08127024c92180328133004c00588550b56026203ec4870bf616fc19b807c81330334046820524b244ca04bc3c310aa16ac01d401380160b2400980970c12033464c800b199a0e4c04c940b1982133415e8ccf0b26322204cc013012e078460740978132004c063809700161334304940b024a331c66d8497077a278c4f6923312a2283465e85b30faa044430180e519a504960098609018e002c15e940b012e049409c84e515ce16040308609012e002c15e940b0272139457385750ae60ef41c984970b26278c4d68c8a827325c4643412580261824063800b057a502c04b84cd199213945738ab70ade32fc3ea877b0c0204e426b4097819a002c2668c9f193a1824a0582bd0d5a025c64b40c783c2002c0e38a390026031c30480cd182a04946088ae701ca139c08887d51815071e0058013018e18240f08c15182e125c4f1814da466588c09ec2bd1805031e06681e118090266164800a811b444c80781be8027002c164801280df1e9c3808205149d004e0058013281601bc2b980cd099a0af4063809b037a056404680991ab637bc6ec8d1f072e0ef4a01825913c6242c45b82cf14da096c45840998016004c266808d0c1201bc2b980c7013606f40ac87d5025a502c2f282bd01320e3c09e86fb010e12dc4f1871d116e29b406f874709b210941f1413d871e19446ed8d210df60532046c0130016031c3ea811100de15cc04d81bd2816179415e84cd038e03342ba808d047e093c177832302790bbe1c783bd02b2349424b825913c6242c45b82cf14da363412dc0df11321d1a127c3bd0c0e03346b082f9135a278a11fcdf51ad234b4191838f092e09641dc931f14cd023603785750026002c06387d5027204b4a0585e5057a13342b9823f071e096c0468649017a49c42e286fb049e12da046c06f0ae6004c005940b0bca031c2ba84cd057a1f540968139047e026c328808d128e1e9c272920b241e1fdcb50847c84b7002c3ea8139025a026ca058651057a033437d825b0c920c8c05e92710b8617042b180392405096e37d838f00160af4266808d1a4e053627283b9029a466a127c71d2aa108fe06686ad01b6182411f86251d1908fe6b1864901d21dea063c06f0026002c15e84cd281615cc066926f018e356c6f78dc91bb2347c1cb83bd0af6500c12c8de913de245416788b102e2288a063c00b00261334066806f28160e7c15e926f0c1219442f2809900c2031c11f86fb08460af401c94f504b633c211fc57b0846346a063c4e7071e376c69086fb010e09641dc89ef122a12ec0a68b2b05de112c8d78bdf2315026606686ad1a9e357404bc0db09ca3a32009c0990026002c51c85e503c2025a04cc06f0bc2004c04c800b019a28e417e926f0faa1804088815902d6055402981e1018e04f63258a66818f178409e808713c622dc063413d8c963112009c09900de002c06681e10ae604946358c6f0af6021c62b89e30136004c3ea88b7037a05640b4815500a6031c6e68c70824b15cc2c08575092e31644f1809b00261f5445b81bd02b205a40aa80531b9a31dc063ca6d01be1d1a04cc00b019a026451c81e1072e17943048c37187204f437d8423096e2abc06d4099819a01bc0f0824e80df002c0378a3900160b2404c40a38a061dda04cc06f0b42002c04c940b0ca20af40e380cd007253d453e80a3040a44b487786fb069a299a051c6510d5a0ff48d1409980de002c06382fd047e049430481e10132028c28c83dd183d0c8663e83dd18d108fe005806f047e0bf62d0832302e21f844ba865b077e39c404d80950366546c958423f818e01bc2d0812514fa03340f082fd013656742484125857a002a051cc6f024a299a04ccc71024a3112038c607001a0182037c00b0592182404c807100de124c328800b019a1c043bb84e100c216cc01c820522590266066806f0c12002c15e80db01320f746ad40998c12033424986ad0bc60f7417c8d61072e1ddc4f584f709321062038c0cd00de01c430481e101320f74637409983c218241ee85e30eee026427b8c748133500c4f18fc507e901c630481e107ba30da037c00b0592002c037940b0bca01c46ee808da81613346ef82bd0846344a038c0cd001601c4a0585e5011a37642668ddb057a108c688408d8016133427b86090016502c15e8099077a125c07289e3022248cc4a1908f011a282c23f85c101ee53ba04cc38f065634643d38259040a0072038d40b0bca354ca0584cd01323552037c00b0592002c066823f06420efc03785e503c201c404bcc7118de108c15e8c2080e3125c4f188b700e21f542d9809b022206f4072815902d2318c63b8a6d02aa037c04b40718c12125c4f588e313d2258c4f192330f4e0e3c038806118fa29cc63a83bd1416209427b87bb0f7e250c28a86dd07de24ec4d8890f040a1cc4051957e8643033400981e105fb1824264812518de0d6462b4125824a125a11fc00b019a031c1e1885507b2) (q (ReplayFast.packedGroup 6 0x2f0c03c8b9081bb031400c807503e2079442a82c30ca2037427286f9241d037612d8ba881b707840f2810f16e62df427286f92c0a0e4c4f189eb10aa220408981c480eb0314304801915a6079403a805517f60b245fc82bd009a2e9455d8bb680eb031415e820b03e200640f280750c12013406e8bb3177a2eec06d83bd09ca33bc95f89fb17162544571862b0aea2ed206ec1f10032079403a80c501ba2e845f78bed0436123206ec20b03e203140f28019043203746008bab173211e4515836481bb00640f28393018a182406e859304b72acc5cb40dd83ca2e245d483dd15f6139405596b701b9086616180c4841707c40f0801903ca0314304810f170e2df415e820a80030ae4000420b809a2dcc259859283e30b2406241c5a83e2dda062c20b00322b4c0f281e7179e071410c8bd709ca031415d8b8d0dfa1944a47817b177e059486040c5803207940f38bcf04322f5c27285e3038a18740cf820b009a2e745d783b903e22e341c782590dfa186ca208a95018a278c38e89bd143e044c5df4219858200640f381c503ca18740cf820b009a2e745d783b903e22e341c782591cc6278c48582cf2a6a2efa105c1e5003218740f38bcf04162a84160820b803207940f38bd90c3a067c00c81e5009a2ebc5ce83bd179e178c0e28a110c120e4c0f88b8d1cc6096438089e313d612dc45b92331216238c3958729256a0b4c168821903b615240b1854b0eee250c24c8483041609f210cc25901c2038c1058b2a83e3006406783a515c6073c5e8811101c903761c981e501ba15d45f98593174503760f280dd17cd062e708801983c20062096c3f91b4e13846ce411f813653f2051c61b01a617ec48180a31d821c2419b820127521d3c25781f106f6404206cca251a060ecc6bb401980160b1c00c4093870e4e7a038c54d0625006600582c3003100c609680258046198200cc00b004a00640bb897d019e3d5c1d281cf250a044409681e700e2024c6d780e51b6a195c0184093801625f40678f5705764a141d281cf025a01c4088809309ca002c011803301da1d1c03086f90c825812049c609143633e46d089e301ca098c9198da31b2a33bc1e38da880e3002c69c8d411a76139430486f9004600cc076874700c2062c50640318646299a00cc1e700e2306c06c8609004a531c62884e50062178c00583930df258144f189eb13da22044a8862b0ae6008c30d8019189a1f641e3937d00c22834625894d14f21d6c06a8547012a55b200cc5730af615d46238c4b022630ec10c80190125044e45b83b9059e241c48582990edd036600581e71856009462880310576036460d83b90c36047c12d81131875096e0b294c70df2182427285e30c5626244c5898d120248d4440944125ca0d6c3ce87730d821b0c1978c470f7252e2018c1e7004a531c628803118a601c44ec8c1a8063079c01294c718a2182412d8c4d001630ac15d803084b7314c27285e300e2306c2b089f513f648d44a8862b0af615d46238c4b107a581413f424f803e246c91a8b02804b002c918802503ce3144127800b2462096c625860904c6311c13083c71899098e2738ab684c3002c918825b1896125c4f4896313c622dc3d386090bca034c27b857504c2145457383eb09ce311c04d87470b66134c23a424f801648c40f38c51004a01c42f28c2b01b2002c011923101a6098c273824f188d098e005923104b6312c2ba86090c36034c3158989131a22dc44082610e3a044c1748c3b0c46311a130c61b2752287c06f89071875096e06985fb1206028c9478337080e0a14150424f8e8e1f5411fc0ed0dbd047e2ba857b189620f462340718576002a012c00b2462179430e88650576079c60d8c5118a6158439389f5246a00941c98497096e0c146254025801648c46298c5101a60aec60d8c2b01b20094038811f189501c62b089fb117e002c011857500e2026c3a380df01da1bc211ec5eb05c1086e4208422838f1b3425041c595a610120ddc851055905f630583ce82a717ac9fd413d9dd606ea02acad300a904e643d81c482630ecc25541278bda55a2092c57302a5001e0038288818f0b1cace40bf8bd62b92051c5fb0b7d00de1d7803681333d5c55140258a82009204bc0ed07bd021e304866880eb179417b404d85ce013201dc2e702f9008e05f826280271704528400d90820982005c00b0592002c00980970046002c0099361001a03340f08609180a303460b8c150726164c09e400d83c2008c005801326c200ec03b8c0b024e0034608403b87fe2c6c1ed83f7118d0036011800b00264d842d5803b182e0b2460a85e50c1215ec006813c80470784011403b8786215401d40238016004c01185a926c2033404d82c9163606f409880750ca2021c42a845b0146026461b40a38df63ef48d982472281021e05183970016004c9b080230b52026c16481bd163604c403a85e502b20f340668087186e319c10d870113c627ac45b88e314da037c3a382bd015650246134087810e108c4f188b714da037c3a382bd01562bec06d40a38026002c16480230b52026c0de8b1b026201d4328860926c20f340668c3918fa0c8410d86fb0c4a27ac440919b24763e9203ac3ff018611d404283e48047002c164802280d7421426c40238016004c01183c30b56215403587af0535008e0f080610026) (ReplayFast.packedGroup 6 0x29e018803903ee08f2048c019006200e434781112462034430481c1014e030c06b80dd012201840628587018d031601880391d2a0e142f2862b018a262a06ec1e517a1035e00c803100723a541b7868f0c1218742838ae701e60732061c019019a17940f28b9d171a086c5eb40a78032033401880390c12000407280d7018601842bd80a681af32bc6d7818919f5033600181e517b100660188018818f2f4c12a8bd0818b48d49b48042811b09540e18381066e12f2005c8510ab1000e001800b0062187400c83010071000e0f380310032000c005807d83ca2eba001c003001601be018818a8007079c018803900fa01bc3ec86190382202c27d92a30b2a159c244848b0eb6000c0ea86b72b9e400a037c031007206c403e87d90c3200c401c801905ce02342ff80d10382010c037928f20064c94ae7408d80fa00c401c85ff1016035a03ec0310072034403e808c814f1794018862b131648d40f2826e80fb186c05181b100f9023601880390032002c347811103ca01e6018807901ca2f4a037d28f127e0c22005d42303ca0b0c005405d90aa50f2005c855001500fe018806e801700c400580cd0786202c30d943d283e017438e87490f7200fc0e0839f011a0e0c1729003007100fe018800b019a2ae40f0803e811b0e7c374826b2d6e586c0e7406fa81600e2025c967134901161969008807f2dc45bb8b7315fa0d343cd403ba682444c0e84031807e0234037804b00620af401d8044814b025407c82a0811b00fc025806f05ce0234a05812c811b029401f8ad30b420b0c15e808d14fa01bc01f80a515a60b0c32885a1009613a4313812d09224d8404a809b01f6103410740a5809600c43c0806f859200fa025c03f147200c416484cd03c2212c63a403f8096031c0258031101e00fc30e8741107e157c16585a10a120dcc3ec9117019e25f405288ce80970b0406e80a7109e0b1c06e803100762b2403780c50c52012a037c0dd00de03745268ac9150200c401d80c5022e53d409e82670772096406e8843071e35dc167870101e9045e018872d01bb20fc93f80dd006200ec3e3884f1a79037642787c7006220fca0f8d7103fa037207ac90b13c6223206eccfd19620e4c08b403180620af406e404590960bd2018c0f5008a00c4425810e81eb212c07a8045006204b60f084de81eb078407a4117840a09641d982cf069a50dc408879881eb20fc06e80450062309c1e193b1186e0b0c1ec8c1506d20e1412c944504ba299a06ec0450062031e0f381e115e501161648044818b213c52540758406405c5768276808b0114018806f83c22b2a025c0c72d19011602280311c2101160d8883f24fe07f40f380450062052425f80f503c209fc60d8c3b059e0ee4b1088b9120e037c155404583fa213c018862701ea0114369809b0b6611f405d8116808b00c40f08c4b09ee531c38086290c4e179441f806107da044c13f94eb0c361d0ca858fd301ba135442c837106ce136424787ef047e0c3a018c031008a012c0f289d680970114018803f073e20fcaa1403f83ca092a018c045107e00c4522940b073e50549b090d1058613a41b885e50996571c4258843116235a466d82cf069a0e3c0374031832613340228031130a3d5c544965d109e19445808075026a04b40d0870107da4722018c045009600c494282ca8063213c022803f0b6601d42ba80c5019e0e944be80310e8d03165808651026a1c043149200807f213c0228b010bc6012c41f80c500ea09cc27b94eb0c3606841f68147026a033c1d2897d039e1034088851712be2a6c1f684f70bc61814425803f12863404458849f04463f820d0c84b1b39051e580807509ee09cc2f183ed022500c601881ce826b212c65a40a783ca1482022c04503ca029c1648520814f213c0c980450096029c54486d3013616ccae29679026a4a1486d8627022d04d61648267017615d411340a785920114526804b0a4e138409a867524a6261404c8f572cba02f4064826707962b241f685c710861c046bb91c902ca029c85984dd0e9504d61648045149a149c2708a4b026a4a142d58ac908b65a3209ac2c705920114526852704ce0fb427b8a4b0af6179456481138f4e1e5a022c1b10089024636980d110560ffc2d392d108e601ec5139098808b213c02282c903ca012c026883f173a2ebca7581fd1fa62efc5c687b902ca4cfc0484045909e0b2441f94eb0e86542c0dd836703a6011406ec83f1d463f4c31480dc808b074c04d84250da6011422c909b0f1103762a0806103420d24216801701da103422286cd01ba3d1485f844f216503760ec8165148640aa025c83f24fe012a06dc169137d03164258d4080eb212c6d7404b857a0b04522400183ca00e400c804b00ea502c2f280c500022ae2062c04d157101d601c80190c3a0c040f38bae80970b2401c818b1d2a0dac347811105ce150400c80e500f2051c09a8075018e006401c923100aa3a541b580d1040a03b4025821680f3079c5e8407581a24f840ea405583ce2e3201cc01915a6079403c805503e22fe437c80c500ea084c3108855176e0b0c01c8651136e2e4a03cc079057a031203cc1e1018a01d400c8ad303ca01340f8807917662eec5ba86f9073e215486882c302f620345d6407983e2031403a81e50032036c1cf80dd17420e4c42a90d10586))) (q (ReplayFast.packedGroup 6 0x194419482b70376261413385d7072e0e6c05580fb019203dc05e819708360cac1df8ad505b620fca0189eb11c6253c4c7802111c2095c10f81130706480c212841109b10cae15c86fb05420d4c0ad90ab06434ffc1904329858619d409d8aa301f60324b228321a406224c1224309a46e4ed2182c4870c2626a425a84da833b193c7194191840603720c3c6fb0df2321a0c2c185207e42ac0ce8f48830b061c83181851efd061e0c881871e790bf62be86fb0e02379217cc6fb181908ee60a870118cd068e56286e10ea5065e0cb81a303323cf20b5c82124bd01c6011823a803705ac00d8023001201c411dc83d0faa16cc36f813f084a0eac2ed407180123d5c15d82c70586006c17c883f0e8253ac30d807107d22a6c140884d03120a2411e826b0476088c27183ed22b50be60048f57058e0b0c00d828124ee04ac27186c326161be43b989bd246a58ac38981e085bf0d4414d429581965a920b5c023081205ac14a8169011e026c00480f92ace448493e8fd0852b0b1c0118409038602540bb808f01360b0c00d8009057603e41d0845d0eea53c4185830f000e1e7498583cb0c360b7c3ca8201106a20fc030812b014e0a060b081df044d029e27186f9014d05be14481df053505ae011816b060a10220b5d545004605bc0b880d502d60254004813f2ad908460c48223051106de07680f90dbe06da051c60d0aa1006e06980230012006c09f812f0812009407e401b8012006c05183a105860aec06980230502084407e89d5267a023c04a85cf0c3600ba108c0090036028c1d080ed01f206d4108828d2a4655b2108c2f90011028e1d080d305b60c2c1468211125e249407c95db0049017e1c693c48037006c14682fc803700241d080d300460a5407e801b01da017c36f80a2852b026c047809508ba028e3ba830a80370b1c32380d305760b0c184947b00120e8401180fd01da134436f83210146287c3ea956d0502006c14a43218e82219424d43098012034c01184d301fa026c047840905ba49f217ec2fd01a6008c48184c527ae4cf407e8409073a0c1616e800885fb03b401180090dbe0be648180d328f21f5452a42df874253a425782df21b10bde1a8829885eb078442281d484331f443d6929705be20041b38250821f043c61b81dd1776077c6a0944304310006000871e85df000417b42ed800220ea174c0012c690b960008bf685c30004a5d42d380025492168c00115310ae60008c8c856f00045d342ad80022d8a155c00116b50a960008de685430004679429b8002310214cc0011b050a260008d7284ff00046c8427d8002375a139c00117e109be0008d8684d700046d6426780023472131c0011bd909860008cd084bb0004639425b800236ca12ac0011be1093e0008df2849700045ea423f80022c2211ec0011b4908ee0008d9a844f00046dc421980023592109c00117fd08360008bfc8417000465341fd800233120fbc001196507c60008cd683cf000466541e58002304a0f0c001189d07560008c7a83a7000453541d1800231b20e2c00109dd06ee0008d14835f000461241a18002348a0c5c0011a5106260008cfe82c700046f04161800231e20a4c0011bd5051e0008d8e827b00046dd4135800237da096c0011bc504960008d2a822f000466c41138002342a087c113021e2eea089c0011aca17e49a480011aca078c4308d40821f0004a198d6481eb078c62840f3a9f6072a072c8c9269e1f8434840dd8a2e4b6c28a40d78f860d4c85740cd80020bdc0bd822306a6056c84f40c78bf24f3a062c4e32471002600080088187000400480918b62279c04840a78d864daa048c09303be029c0488c33251231d437d8849071216c42758c2325aa03bc2ef863513b9029e1c485b1251230e463e884d0df6184c98d897f0d9227bc48f83af003d02462d892d50bbe18e441f8613126a4c6c30583892512024405385b125aa177c31c883f07620e2437d81ae814f4c6c3058a7318ce31bc380940309ee12dc4f189ed12821c7445b92330902120c4ee92b501be1efc3dd8a6d02c605842a483f10225024e0ef85b101260834053931b18c5029e63b860f251231d442485b125aa177c37c8593096e4f7461140938b624c6c30683af0b624a2404880930186319c634884906aa18b405340c3a512030c426884518f9030e1d7824f25120aec60a4093a51216c430680910126319c6348c1f1092588c4fa9235092e029e4348c6081274a242d8860d01220ebc94480931852309c422824e812717bc1c383af0b6218e441f80930df206ba049c5b10c7220fc944861312fe31bc24b89ef123e024a048cc39186e30bc422838d0b2617bc37c8c1927ba12da03ec0d3274d01e60ef8c6e80df0004ada40558d16049402a844d0892473202ac4552ce901366bb8d430cae36c201fc2091b4100e650d84972c0a36ba018c2091b5d009e27b857706fd006637d823a80070a94000c1e703c200640008031057a07945b980030592043a001c003170e179410d8026806301bc000c03f03ca00041608031003200e4918805500562ebc34781111d2a0dbc1b5838506ce17fc06880cd000217945eb86fb096e1c7407780f3090e4a3c07e82b700f24b44203911e800300fc00c804d00fa00c400c80392462030c000868f022217fc06881c10122189405381e5018d) (q (ReplayFast.packedGroup 6 0x31a20b4c9f5246a125c0858c2e82830e3427186f9288227ac44081bf0ee621b43608054821706fc0de84dd0dbd041e3618106821316c400d410789c61be418440d989da036422484311f3103667c6843d237d031691492230ece4842049c3e70db2405ca3d8434809b01342d2801a806f00dc0ed404d809a17d400d404da5aa006a01cc5c51af5009e0f2801b01f203ec04d8095011e16c414785690812009c0a085f509fe14e429b87af0372103c08589ae804f03ec07c801b0b62079404d8095058e0aec0b4801b01f203ec2d8828f0ad2102419b812f022207940ba809b02ee025416382bb058626bc206803929ea030c013820f00c201341c983991855013602685771b6233ec3998dae809b36d467e8db709c60032013cd951b42368c0138d388073025404d80fb003616c44d7840d01f20a3c2b48409066e04140838109025e070c31c81e502ea05dc16382bb058609b41e580070072024c1d786110ad61ee425387eb0fa61f7434b814f13ba53cc38e8385009a208c06281df18d1031603081df018a31f2026c9f513fa48d448f83d3009a2c0c1aa81df185d0136087849700f100e607d80f9003616c4147856908120cdc08381c3020a0aec16181e50796001c04a809b135e1034084812f022218e40ba808f058e036402682850c2215ac3dc84a70fd61f4c3ee8697029e2774a79871d070a208c4fa92350072286ca20810e866f03e400d85b1011e026c07d81b9012a0a3c2b480d505090a3e2e29038850b244c93e89dc82d34f5419b801113b9042e1478285013605d403b80f901f60aec16181690b8a17240854169851e0a1404d817500ee006c07c80fb05760b0c31985cd0ba2042e2b4840902d2042cb4c43378bee57349e1422986764ffa0f2c01b01f2214c30a809b011e18e431b859b0d5d05d6a2d801a80d30e6408085ef05c207c49da8259016a27b41e0806882c705d40b181e303ba079411481610a0231d2114c17502c608a4a138254845307740ba81e302c6079456a8a6702b60af411485f903160d4c11183258586194417094348453040493891170156485c0c582e103e20e5c1a9940911ba238c473890113d6298415994031472208409a41e598a2089c4598db482eb058c0f181751b6a078c11381dd18a217e4592822682eb058c0ee8861107e09541618a39026a183c1de82bd031604042f7816105c207c432883972806096425b89e313de245438e88b724660b34412817514ce056c192831d286905d61de860f104a1ee415e83bf068a29c4888817528f6037c114416383c60774080860d02c620fc0f2833702c226142f7814909ee15e415e818b05860b840f88397280609644f189e913d62cac4a1896311c6080ca04849d01b90cde43081e5907e314411389850bf2031c9c38daf022232d427b85790bd2500c4f489630a2e0fb456e8d9c82c7078c0ee816318a2509c113416382ba15040ee818115aa05ec56a8a6702020b0c0f286510e020d4c8554101865e369c0b1886102024d240b1410182020bbc0b185f903ba319a197c1010657078c177432990a6185489f410186520f340b1943302010ca60b194431b4d0c8699594e929e21bac3d442b7a89600ac1774267821e047463742399082084a11bd5c3037d087e054840883db23b450a41e583da05340f281df196907960f881e5265107b60f885f925aa07960f885b1172e07740a681e3134632d20bec8410d4d05360a68b7103ca05f44298c170c1e217460a886118120e342d8883f25aa4c6c2ef8c0d0df2164c25b93dd180505f60f2814d28522dc20a6c1e5029a166410f8c1703c6302443082c9182a485c2c885f7181e303432888410df248642c2933b1815053610f8c170c1e07940f18c0910c20b2460a8c1102ba4cec605857f011607b40a688a9035608dc607811d09ee301456a8c07108205f211bc97303c907b61ab835303d9087e0f18c09059228e460881e510a6185460a81e318121eac8fb8621181a303cb268c0483db301456a8c0681930af406441538222054a0d0c1c314620ce40d94113872a503c13d40c9819206bc164818b05860ae4004821f107e496c4f1923302261c7464286210249044e164818b019206bc16182b9043e20fc92d89e3246622dc1ea86fb0012188441f85d70316002409283bd0c1e20943dc81ed061208e4150920d0342185c2ec92c9046e044c27181bb2012121c06f80e909aa076c0ee842702b20adcb5181b68473183c1de88250f720b6c888957d254d07b630783bd104a1ee4361811303da0b6c88892a7068a037cab294cc83db183c1de88250f720a84a97920d03da08dc0d0421f819206bc2f982c903160b0c15c86fb0bae0e5c004839b15aa0f64150837707520f0c092860f108212dc92d871d13c622dc919920d104a06843dc89d3043e0c2436086c31cda044a10fc617031608dc08984e30376402424380f901ee135436c86471dde1312064c0090592062c16182b90df600ac3288329056e0e6c06481cf150604cc10f82a106a6056c85595530641087e004839b0192073c08893110b8e17042e182c903160b0c15c86fb0056194419482b7037617bc4c282670bae2b54379883f04ae500c59589e90406258ca65879d014e273408981a1043e03e4333421fa4060654a3d87fd0471032600482c903160b0c15c86fb0056) (ReplayFast.packedGroup 6 0xec41d6812480fb1c2c51f81ea80f72bfc098407994c220845204029875a096401488a280e301ac21d8fa880d70094019845108723e62019c45508a6143a013cbdd08c5009621f95ab08ae11048f340118252412c07e40078022184c0128007004e0b1c15d85990b5a01ac038804d006601cc07c894900b218dc3f9834704564d7a039c06101b213b418381f2806701cc21580250fbe0aeca3d82c7000e0044038804d0066009c2d68599068e08ac10e809d1ea101ce15d947b058e001c0088071009a16b42cc8033085a005c03d821d1ea101c60358025002221ec0038033270e009c16382bb0c9e4cac2d6859900e251ec21690e3068e03b43f9888a80e3168c0a885ad0c26190c98c84d905de18dc07c87fd00c2022c4918199132501ae012801110f6001c2d685a30b32184c01382c7057601ac327932b0d1a01f44bc840d2632005c115863725722c9a035c5ad0b46166420593bb12da005c11587f3068e51ec4e08642809b16b430987fd0daa00e49ab4033804a0b6c1d08011270e001c01382bb0b46013401980cb05163f5c18695cb25a61fe41a3803f2691013601282db29e2004400385ad00c2168c2cc8027270e0e8415d87f30fde1fd40fd87df269225b431e830f061a572413285c900b20bbcae592d3051a0cf4049808b085a091417f8811031a3d32019c011000e16b403080250b4616640139387057600cca3d834704564d7c969841711361034177808b1246066401ecf331e6e111c79d40338022001c2d68061004a168c2cc83a1270e009c019834704564d7c969889b081a4f644c982ef0ff6066433940338022001c2d680610b46009c1619387058e0aec03f92ad1382190c26c82ef062603e406c832b0d860132008c02705860024008819e804b009c1618033033e00cc0048011aab20e8406781cf0266009400840338066009c195803c80b303e449283610a5900f616182bb000e009c01993872a5e0bbc2cc803d019a077460d404d83ba3142023c1dd01e900ce15d952f01a6001c019861312da4a449d3883f0d1a0a3423287fd1ea211b428f92ee806748c4019403d83ba30ea018c1e30099008e3fe8f508023008c07e400780624b54161803d004e4c6c17780070c26011c07c89dd122618e49c38011009b07746244011804e0b0c9c385df0b92171c17780fb058e0aec0ee883f1896314460d801113c648cc677885318a5004662886f90d6e20fc40a885300224cac0b3820f034e14348c5403d80624c6c013832a8063001c07d80f9001200cc011c3a10046445c0e7841b00f62492017c487005e49b4035402f807a4aec2624007804e0b0c00382ef263648c40cf4007806218e4429803125aa18e498d802f000e0b1c15d804d00e6519498c8321111d01360188613008e001c017931b06260154030403fa8f6270498c4033804e0b0c0cf40318586009c0cf80cf1396008c017841b01da03f2017c02700124e1c3098047005d001e013800700124e1c309931b008e0bbc017c1511395001e01383a100624e1c30992d5263618e449a85c30b920bbc01782db1396572c072932d00660c3405d800708fa03fc3f8834680671fdc4c0402f804e00c498d82ef25aa17243c5802305760b0ca97802f01fa03b41e580331526001a019c9cb09224a1c0c781a5034e3d0a017c03125aa17242e3878b0742008c15d82c301960a0c07b8913084a00ba018c3a10046009c161846901fa03b4278819e804f009c0848079003601c408482c3003601e49c380270122030c019931b006218e441f804d05761e2c0df81bd020a066c0aa80fd00b60164053847d0d821fdc01f86f9020e110c1048cfa820f08246d84091a5aa170c44486388067042401381bd0212006c96a8023004e1b8426e8033020a06fa018c07900364e1c084804d004e0b1c15d82c3020e18e456e85c70b86184c14781bf037a0414827815501fa016c02c80a72a2a11f404887f70061041e00d80790212009c038d31b00e1029ea3d95ad08f501e605382c70576009c026810900364c6c08082c300f236bc6ce83ed270e3144680810714fa0c8c6ba82230246043c189810b0281048e091816920aa415c7978adb08ae41620b4c86d22ba042e7b3845322b5041e05382c7004e0134084801b2636040416180791b5e36741f693871b6a15dc0a081bf037a04140aa805910da44047c58247230d01e6053801b270e0134163807903be042c08380a7058e009c026810900364c6c080938718ea31742bb814189260fb418991871f160904126824722ba47344ed91008217041c053801b270e04240268027058e0aec30893c302020c4c03c81df18ba309c1f68a7d064628745334107814e006c9c3804d058e01e41638027009a0424053801b270e030c30893c3020e0504085805482830aec1638027009a0424053801b270e030c0a0947b0c224f0c56d86b30c721b543fb86890411050606186112786050429193050acd050608381f9021721b40df410783be3172053c01b0212013401382bb05864e1c030931b0c724b54011883f0bbe05040838c4b18920fb405384e30df221643d3857718563134189829514ad041e41f931b0216278c9198107107e33e467788531b51042e1cc94410216286a0a0c10925aa18e40118061270e013401382bb03be20fc98d8141183e31840b48cef10a6)))) (q (q (ReplayFast.packedGroup 6 0x17cc05580fb097206d40de81110ae6072c08988af10224fa2025c4f704b2001c10186d7009e1c0c0ed80ab01f6265c033957f00da52bc46e84150095076e03a84c511c61bb43c181ff13d6187a0e2c16705920024160883f0ab2070e0ef82f4838307a410941bf83ee08f403594048353184c20140618d8601820d3c57f00c1068e21e806082bf10dc03040d782be035a0cdc8510431024e3b2809283270e8c27840278d32009a0c7c01708b100761cb801c82ef229c0bb418d80d20ebc9318182831717ac2f981d082ef05dc004418380362c0c0b382e1113e09f20bfc399140a496a0bbd46102ee214451c80c482ef1f2c3ec837d0a120dc41b384af02eb1a14a5741738b0a01820b4c5b326764a2436586d10c721fc43fb809b037a1f5408280070ca20b2c982809b25aa024413484dd03de05fa0a1c5b3013606f43ea878b004a571405d805b0a66104c4028565098e0cfc7a8412581360494369804f2a2e0b042174125800e16cc04d865105c204940ca80bb08f904960b3800700120b8432882cb0136050c7de91b3048e04948a041438da2001c0a18864824b001c2d98051112501f630b817310ce01f43668125267a03e401241258ab61ec4004407d8c2e01f42008867008a053c238832d296a0de41b580f70012049426241678006006a0b0c6892981054e29d82ee829708c40eb4149837e272c177405580aa11f4030414782a2029c01ec061007a26644c941438a8a1aac32882690401012629794f4800720fc3ac80030e82001c02441418c420022001c83f00120e6c06483d90eb20f0c4208297077e000413f80030472056c1a983252816032e0ee81d480071d6441f83c3000e032c12c86fb10820a5c1df800100060ea41bb837506e60dc41cd8a3504c617ac06688e9053e0a7438e87610eca037c0a08233045244bc0ce8d088283001c0a0865122d10506804916922ce13648428e4d0d0606a4a6087d4814b029410b413581060d0a092c6d728d1048e1b683108117022c030402588f60094030406d80da52b4039c47700e504661f6806080f327dc4fc890511da01e2079c96f115a03ca085ca9b213d04264b682ee820f185442d87aa807b00f4083906b08aa41b2083c44f089241e207fc1dd189903d63089305153d039616d83bf057d034e1cd8fd6819f0eec34f8828816f25a4483855529ca038c98340b18f3e0b5c3c94071840e1e8c37f801c80d70bb411e4069871a0e5c0fb403f946e2424a94401b80d601c4173800300e201a40f8838f007e051c035801b041a0d3c16782e7107e273c0a481dd02c2502c1cf85fd245e0404088940313d223ec05840698036083406980b7107e00fc0a3801b041a01c41a78068816f01ac03882e7000502c617482fa80d7089c00d806a80e3006c1068071021e039400dc0b7031603d406782a70162089c00d83c90012202c0ef8161038204ec1d1867506c606d405e8083034503d6058800901f619d414040cf81620a040038009005619d417086512406019c12240b78162001c14b82ca81630024310801a80d300fc0a380cf15c60e940e781530291006e09a806904aa182c01f81470f86006c058883f0192002400382bd146a0e6c9d8822302920dc427b81650ae21c74394872b016e22e44b489070aaa037c4e140b78bd607c41cb8259007e051c11183b7055625bc49588f105ae02dc06687012a5e02d2066d23512de0e5c40e951304ed02de1cb82070dfe09da05ac93b12b6255c07081c514da0c648a540b1803602c415e818a816303d401f8147026a01a412a920d13f223b44fa9235115a006c30583b7055609641cb8a8d0202502c0b085f3276a2744478878d0dfe1bd43ce82cd05ae0b54087839b061e04440a181cb029202b405884f703ea24ac14f872b12b5006e09a806904aa00fc0a382270e820e3400d81f102962a34087832f200a0a02034c06905020d8c0044069819201a406f8135003607c412c80cd016e20fc00185a1146a0d8c0a481610bda000c1b1816107360b7400d93b106e20dcc11b8111016a025c24383e501521b7a05ac1f102020b8405a8112816f006c0f8839704b200fc0a380b70e3a402408082e1280627ac4f188e32c1a09ec08780b506c6058205bc01b03e200fc0a38921190901a603481350c1e00fc0a383b7000e088c0f8944704b20e5c47788ed016e22fc4fc8a6d064e20a207ac01b03e101a603480cd844e00fc0a38135076e1d0400d81f104b20a041b18193021e0b841af4069852e00fc0a38135076e01a40018363003605840f889d307320964111813111d223bc47888bf14da056418d866b2a8901a609a871d007e051c1db883f0b42006c0f8825900d2043c3c689f5117223a495a818314d901a61b182dd073605840348097201203a436f80cc807f002401f820d00e200fc072c20d03ba058ca058160807f002416d80e5107e006c04c81f102c20a041cb82bd073621540c581350776096403480f50b1229c40b684b9007e53340ce892e81eb20fc3dc87eb256a0c34ac189f504061b5c4b7859e81cb2b5404c828080e3078c113406b83c60832019d20d02790096012806b006601c47cb40d9898a14a44d740d383ba0582066c409037d032e0f88841022d031600382ca814f043c08c8266813b03142ea80938ebe1d8c910407f80fe06241dd813c80ff) (q (ReplayFast.packedGroup 6 0x95c052406f800e00fc02186fb028207da036c1b500bb000c2838009000e03ec443809b012a1314924831080a31bec1814043807e00d4003801d0026000c2f580011036278c919804303ee33bc0a08116808700d41dc80350002000c2f58007003a004c40d9413006a1c7400e80070026000400185eb1036278c021800904b2242c166805100ba009ea098727004d01461cd85eb103627ac47194090156075c10189e912c60c2c186862128261e74097813f0222141c38e872700960fac924851b05d613dc127404b890e130c15a852d01020fca022c09b0e8e16cc1484043852e1d64062403f806a0a5c3ac83cd018900d601a83af0192001c00e8013000617ac0008009033e10cc0ef86fb035e206c02f80c113c627ac440835105360b6c117804927ca097436f84f70c1a1f544a1806108fe1dac38e80ef204900d60648007003a004c00185eb000200240fb818903c21bec060925b13c648cc0cf80ef0a8a04f495a84b70f721c749d484d92012096c9068289078a4a9c4ac816d045a08bca8d96a300a10076015800880230624035940880070024003801d02ee000c06482c90036011451a8009130a03241648001000e009c0098010804f032c109401387320e5c0a6401180361c9c04682e1261612da001c01d0012001c00180130022000e51a83630005007601f8035003a00040048007008628d4135826f004e0d44802818c808700fc0098010807f002431080c900120e6c00e801b0002001c1dc8045130a1ecc51a803f04060c341668043022e05fc0ea4043810e0c0c1cb8286806b007400d80010012001c01a82bd019216d40228985008501160f38263072e2c6410d827d2816062a021c39b05b61ecc51a8335061a1a4c10187db007f00fc0a681d503ae237c677403f82960c0a01ac009000e00d200ec009000e0b2400e8035806a00244c280990021007616480010012001c034803f130a09ac13782a506a214141318851003a004201fc0070592002401ac03f006a09aa01fc027006b28d40cf402783be0742001c1d103be09aa000c83f02ce000400380090006066c01a804f02ee009c01f94970ef24b74a858fd30c360dc41b395830c761fbc26a834900a900fe3c186cd0d8e055c0a7403582ce00040d88167000e00240018a3505920494b2e4027800206c40b3401d800e0e8c8029253027619d45448a47031e1704ad280fb017a0dc43ba81b52cfa20e404287f500e500560fb82b90416088c1a881df029a401409d8a89148e07f4b228119228d00460088272802700244c2819e8023078c135400382ce0b24160801100020b4c0bb8167107e06c430d82e502f60bbc0f182890312088c08540018006211401381670592000c008884504fe0d441608001000e01bc00a85070012004c0968701024a141c08c965d228e462c96e8232802700240b382c9000640140e14003802a17ac0b382c9058201fc008800700d2000c108813d03ee08fc144818904b201c40098493003a00d401f825b0c1613dc06780b10e561ca446089312a5e059405a892b117202da01fc00902ce20fc3e585a11442011403e80e9036d00d60c48167107e1ee441087c3053e096c47485a114fa23c4403831d0efa454a00ec00902ce0b24180801382ce0b041648189000e0044108801500fe0024009800702ce0b240fb823d0e020b040c4825900220a2409e8211002a17ac283807f00d220fc004803f003a00d43ce95790232597435e915f0f064b74a2c951c806b07dc11e8701037e28bcac6401d806a1e0c96e880104661e748ab91790492007201fc1f704b220843e1829f04b623a41b1896f00d609ea009c1f7047a1c042f5806904b201c4144823f027a0b4c125803f04b6012c1d1815b11e601e416b82d5008622a446e827b015602cc0579311039e033408887b900da004a066c15b0c1e01ec41480e3068101b62b9859d011606aa025c1f705ea01ac08d8112802b059c1648007001200541358985146a197c125404391ce24045308821056500560b382c9000e00244228263130a28d40e082f48023059c16082c9107e00242ac8011130a0054131884504d5005600480110132059c160883f0ab20054422802783c6084a00ac5eb002200241d18015200604440b382c9107e001c0348043004e079420084f704b500560048011013226140b382c9058220fc00382ef03c602641d1855905b607dc0c4826b047a005412c85eb0e021f2c3f0817529861e74ac6832d01560ccc96480e9032500562f582ef027a07dc0c4823d04b6073412c860f0e02057427b80cd117225a4536925f0aa2037c3dc841502ea0a8c26c401182ce0b041648009107e156403f8317000e01a417382f50be607140fb823f03120964008823d00d606fc0cf8701146a01240928fbb022609ac12d870302321e3c08a81210be221c407180e1002900460048167058220fc2ac82c9038a04f43078189000e07dc12c82f50be601a40cf8a35009209ac12d84f7009601b40ed81c903ca004426241e58dda1e0c0ff8801100e1e742b9850a80234f5c0f480fd00221df4369827080230b14008878883b701b40248007146a17cc41f81e5098a4f5c1f581db03d303e41ce933c83b717cc07e80df03b63c7c40880dd282e146a0f2c6ed0f0607fcaf3958c83b7257c4b288b7116a29b4b4e81ca80db) (ReplayFast.packedGroup 6 0x27ac47186510a7a002400582db002203240c4819f078a0e8c3e7836d004100460038005001e0b8400080030bd60e5c40d89eb11c6006c004800b05b6141c14b81d72812080c008806b0736034c36283b928260394013871d14c64cb2008c0090746001c002800f05c2000400185eb072e206c4f588e30036502405581d704060a5c17789e912c6194400582db043603141df80d307b20c340888145026649c43ce89cd0b86170400887f90fd61fdc2b5934f26ba0652008cadf0fb6093a007c009001600140018001000e0b24160823d03ee06242f580690e02500c12c89e313d227ac59580712466258c471820300220e8c04c82ef0772242c11f82db062e04e4186830b027a1e740888c85256a1ca439589cd0f221f32005c00f002a096414b800b000a000c0008009000e0e5c00e823d05121c04a0189e313d6239c471813114c2004413d80df0e3a0e8c055852d2621007600e82d305ee144c0ef80ab0cea0b7a00ec3970bd609641dc85bd25d24f4448c879d12160b34195936702550056007800b000a000c0008015058206241d781bb054217ac1a893f6802b001400382e10036003c00580030a0e000400a823d0bd60e5c40d89eb1102007416981250a7d007600080030016001c00282e10ca200542f5800f072e206c4f5888113c6259c9198289047a031400d801d05de056c0178061006605dc568813c806705ec855402f8a0e1dcc3b589390e3a03bc54784d904b6073420a84f7014500560058007000a003c0018001002a002200ec005000e194417080030a0e0024092965d0232462a00ac3890036141c0ef818d05a60d4414c829b0cea2a240558939023219ea007c00b000a000c2838001000e07dc105800f05720b041a8818c801f001c00580050006002414b81f7002a0caa005c0050006000400380c90592006c17083b90282002c0fe820b022e088c3938cef163207b44fc400b801617ac10d812c80170e5c12c83b90bd2003c10d94031656263c156827f00e2278ca09804111ce097c48587250015003e47189eb2805002e09882d505ae1f22002c03500360b24002801d033d001601a801b05920b040049005000a06bc0ef8188800b00040018007006a006c1648069000a00bc27b800b075a002480282c10bd6124c17381df0866074c12c81b100e20754078816f001e23744af89e3007e206405580fb09721e7413a81bd040615ccb3f86b129960374171947b038e0fac039400f8c1a48cc4858943104e4ad439587290f76256c326800f113900be0058009000a401401a801b00660b04a7a802e8067077c12e400b800a00d400d82c9001600cc12d802f801204bc1608001000e54bc04b82eb0dbe0f9407480fd2012221c017873f0efe24dc2ee4033806a006c164800b0512000c2f5800700d207dc12c8071001240140f0823f000a0444249800109ee06c402180330279010e004803500360b240008003000e01a4088900503c217ac0d8803f027a02ac1fd920c8017000c2f58007006a006c164806903ee09640388009200a078411f800502220b0424980010772012412d84f70c1a002c09e8033007e02ac07d84b90226072c0de86ed115615cc9198517104e0fac38e86eb280100fe00184f7001204fc0888035003617ac02287030a2e0fac2628779009500ce30683b912be25949198943116a209c95a81cb0e561ca43dd80ad12b5001601a801b0592001400480070002000c28385eb058200fc019804f04b2002c09e94f504b613dc043806900e240140f0823f00fe1f5402880430e06037c0ec805c800b00d400d82c9000e000c2f5803f04b201a403880030012401400380010bd600d400d82c9058200fc019804f29ea01a412c800b00fe077c12e84f703aa074c043849305ce1f54381805101be0764070805d12de48d447889111036206436d88f5090a1e743cf82d9112a0c4400280b9287d01764fa8969104e040c2a84051800613dc0048007000217ac01a801b059200fc019804f05b60964034849305ce12c4395872900a24ad43dd805d117229b4888815906ce24ca02ec64d11e2244444e800f12b50146003803500360b2403480030bd600044fa89fb246a22fc40d8a6d0dda0564036404fa00a05ba019c03f04b2001c01a801b0592000c000800900a200d400d82c9001240140f08317000e01a416080030bd6141c000804f008627d402e86d700be01bc179803280df1e0c03384c48067015436c85a110a200cc12d405fa8f644bc037405d800e0b04004804f0006141c2a183110f5a071c02f924900ba51ec037d4a500e501760008f510b1e1e1402e405f802e0254543404f8136013c08f86d30dae4ffc7a84051876601a42f5835100be4f4445186ed0f3a246c188896f04061b5cae9957e808725bc91a89d10f3a0c4407980ab00e900fe0049005000e00d400d82c9086500d60008009000e007401a803f00861bec0fb814d07360144037811719de27d44fb923511b227443ce80790faa19bc188830f00c2082c10182cd0446094c05080892642098203cc003001217ac00e800700861bec0a68001006a01bc08b8cef13ea48d44e8879f13f627e447688ad0c1e1c9c01f81f700a20b4437b86ef0026124c088813f025e072c05580790442088c112820b077e59842d7816d04c21b7c27b809f12b6250203cc3b9053e))) (q (q (ReplayFast.packedGroup 6 0x3ec00885f72802117c2cc85a30ffa266c80b8f50807f121c000861312da1e143bf93a701ee136a008c0012636003e1778041001e00440008639107e0a3c0248043001a001c94480c5074e012c02780f901ce03ac237803e809f0f1407e86790136102403b81a08097000407d92c7007d01260218001001a001c88586390f0e03141e2804b01f61fc41918235037a05240d983a70ca2030c0298155003225fc29e85cf06760122025c00d000218e43c380c5078a000414786390fe208d40d98e7b01f2087a007c04100020bbc00785b1011e03ec07c8001000e4c14147804b08121b7c06d404b85b602a433c837306d6570c0d69570801f0bbc0208001056e004400081bd02da052436f828f035200040de8149027e05c4925800f009611840a1404b800205a423e401180960bba007c99b0002001c007842d0c26004435d80e900ca0d1a007c081001d01364348978809716c40004045800e00ca020c00105de16c4020804501360242024c0070ca2012a022c049000e00049448651001a03142d890ed164a171c02281bd0292013407a816100950116000828f001a001c07c80fb012a023c33c89dd0812035415882a9008a06e2026c14910da0152025c03324050126a19800080830bbc00085b1000e010407d81bd00c6010ea1d800080830bbc00085b10082026c021404588ba0e9c46640438002016496a404185de00340009289018a16c40de81490dc2041455f80fc802303f40088214806700640ef8032807f06f40a48055020a28ea01ec00d000e00043288035030a03e407d89e10062077400685ef008e078c01c8939066240ba01cc007001a004c000878b18a61a9425b871d0a5a2b7201ac1e3003100ce11d814d0dfa0be200cc00d000e006465a86fb0e020402017c1dd03c6312a016d07d0332468a014c5f70c6e00e431c93d711fe016c004401f803e000417785f727d5007e0168bd90426007c5cc9387122d007e17782130852007c5d5802d17b20ebc0178029170d00be01681df17b100a60168bd904260bbc06882b726662ef41aa80290c5a1bb406c8bf4803f00b45ec83af122e00b45ec82ef0426034415b9333177a04441608c010df6213400f891b12de23e41a5402d82a6084a013cc4b02323122010c7f10049007600380590039003600682c90002218431c85a32886509c4b682ef0042058c05340218042000400688610072001c99d8501284e25b49a4805900224bf409480ed059218e42d19443004e1b5c56d8f50804f0bbc01e816302a10086164800d0002218431c85a30a02509c4b6944305de4d2499d805911164c64076897902c6051a00ec07300231adc269842d001f558407e400d800221844b6800d0022003c39382c9000e000499d8861284a509c9a48501288618e402c82ef003a0e6c56a965d07b205ec1b886c5004201cc93e875480431fec128401d85de054432881970d5a022c1ab8f790ed23e12008c2c9000e1944000933b10c2230c0bb86bf065218849a4805928860bbc18a8151099e06143b482f0801f0b24003865105fa003c000933b10c20af49a48501288618e402c82ef00c2022c7d88fb726560132007c0012676218438e934911164c6428086b50126595404e400d8002140415e800d0002003c5d2886103ba509c611400fa8860002006c00128860004430810900020af4006800f003a000499d808b0021007635f832903ba3082008c00110c20af400894251a410046008801d0df62104000933b10c20b24003896d269201643288fbc803b000443082bd000e5094644400f80220af40038001001e371c0be801b030e041c648400f90c20774a138c18801b0044000933b10c20af4003839b15aa1884006817b07b20dc4007879d0f6600740308d2102ba2104866401d800218844308ad500220af4003801d192232044209596801f003c400401d8002218401c80110df60e5c27b85eb07360f641b8933b034e0af4003881d13d2258c09389cd0a2a044408c80c70616001460f40118002218416482bd000e323c31c85012886168c6928ba91a3e006c08786210021006e1cb820506ae04743d38885017d00466968ba91a4a21841cd8ad502f633d41ec80d706e21fbc007c4c729850036000839b000e21841ec837104a21fec31c400bab7a24ba004c5a30b5a4f52002c6d711220a4c47f400392720032000c0090016007400783cd05b6001400185070002001c00882c127ca08bc297801b05c2060c09289eb00c210b4440876b0e3a00b2008c0090016007404c8011001e0f3400280210e0204aa010c00f0016002400e8099000617ac00883cd000a141c000962b13d204ac4b18049024a04640ef81af04ba096427b870303222caa00ec00505de078c0074011801e0f3400580050012001c19580990865003e004800b05b600140018001000e003c1708651002207dc0fe82bd073603242f585b50772006c08b872719de2c6422189f513f20d7491a88ed102a0a7c3ce824329864cac8d64011800e001400782e1003600240058003000217ac1cb881b13d6238c0088099003a0a5ca04806b043616d4096872303a90076004800b002202640038005001e0b8400080030bd60e5c40d89ed110627ac47186510192062403581e1039609e40888203002b09a40914011800e001400782e10002000c2f583971036) (ReplayFast.packedGroup 5 0x3407d831f13e6005c0b181e303ba00c401389392391005e0058044802b002c00480070002005407d89f300660004004801501f627cc003800b0ca200140ae8541002e008c7e3802c802f000400480fb13e603e40058005034e001400681e303ba00c42f78038802b001c004800b0ca200140ae8541001a000400b801f03c6069400c8f490ca206040bd822b004a021433e932d021a005402a8fcb06222c5c05d4015912600540624025830208ac3288029004a1a1c44984130f660c4499680832405007e0008017000e0024005800502ba15040c0801f13e6008c115802b00520094343889308261ecc188960701f900ae2a08009000a05740058001002e007c4f9802b0045007e0038651000a007c0158035218900ae0c08085265a272a00fc0010c7200140c0800700520094343805711261fdc2098311130a04dc011956102f1005e0058009000a05742a081810002069c00f8025002e05ec16d802b00ce18e44e587f70fe24cb4b3f81348057002c2a0800502ba00240d3801f004a060400b822b226e001c328800d000227cc10780308047001c32880452189007e00f80550d665a4c85a90bd0caa3d1a00fc04d0001005e85d90bd03463d1a005c0170012150400f8023001500a62d684748047000401585f7000a0604003896d2636500456e92910ffa1fe438680fb005201ca00fc001001200ac2fb8541000a060400f802312da4c6c56e87f9202e00a627e927c80471504005c0010bee001ca0380f701de002a00fc001001200ac0078005001a001c0f181dd008e00bc0098c530d4a053437d85eb133e12da007c0010c2a214c3d580110a8200140c0800110f605ec007815d001a001c328801b00321e2c0ee803d004e21b485b401b83c60012008d3ed0001002e9f5861315ba24d40054009800a078c008801f00020044003800d0012043c9a28d3b0d4217ac27b80050af200340038c930df600042fc815d0c1a206c4f188b712ce154420a93eb1a8612dc4948a6c8013000400885f9000e00ec006800502ba15040c08009195e008c102801b0d1e26ac20e401b801a36bc0038caf0df619448794009800a00043538dc7107e002400c4011800e0034002801103c600a40a68c2b0036312a014c1dd0009008e1ab8d3a803f16340004017a7de0002008cfeb0001003e1948000800b000400885b10009002e2fb800b274e005c44d40098d1e03440144005803e0004007896d001e00fc00080110bee001c00292911d824e9c2cc85ad001249a400bc19d002e10b43214005801e00fc2438001103e004400380f701f6501c0208305055e001401140418002184c00780f7267a)) (q (ReplayFast.packedGroup 4 0x33f44f5871d110203bca03853f1b45004e00086a10009002e0009331000b00140018009001a002a007c0090006001400680430017078c07f40098012000438b800900024b5400380150ca20024000943b0026002c002800d0b8617d400b8019001e24e4018400f800a00340079200803300040048877269e108407c8020802f005400480012876011200ac0010012269a009c0090c720002007c173005d002e00480012876001400680468013166400040038036000c0009331000a077400182c1001a306c003814d02ba00040048c5310ae1d0c42f8fd3111630ec3dc80df00f500260068003000a00fc01881dd0582306c1dc8007029a0024017815d0c1a207c00580df006e22e445e88bb246a23b443f940302d64cd2005c5410006000438d861310ba18dc02c803f001203f444586450efa0072004c00127e2000e002800b006a005c00080150b5a168c2b980070012002c328800f000a05743068541030200340b181e30006031c4f98a47026603dc00989391b4236a465684f70bd60ef4420839729ba0172009d1c91f4a43040af867d23d1000e004800d000a078c0ee800b02c6000400a85ad0b4615cc007815d0c1a001c018802f18a61a940099441000613dc1de9235183603bc02e4017800200542d685a3000e00240058651000a) (ReplayFast.packedGroup 1 0x8613126a000c004800d0036001400380111b6d001e009800f000216b40018009001a006c6d585eb000e32c41cb800b1b6a1bec10d881b096e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43470 : (runProg 6 (evenMask 217) (s43470,get4 s43470 0) p43470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h62 h72 h79 h80 h84 h88 h92 h103 h104 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s43470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R Z3100 u92 92) 124),Z7030,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4051,(R Z7798 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,Z5053,Z1750,Z1750⟩,⟨(R Z2381 u126 126),Z5978,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),Z3335,Z7283,(R u65 Z127 65)⟩,⟨(R u88 Z1122 88),Z4322,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u45 Z1879 45),Z5419,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2548,Z6414,Z2548,Z2548⟩⟩,⟨⟨(R u1 Z408 1),Z3572,Z7524,(R u1 Z408 1)⟩,⟨Z1332,Z4528,Z1332,Z1332⟩,⟨(R u109 Z2121 109),Z5538,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2754 62),Z6648,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z565,Z3738,Z7626,Z565⟩,⟨(R u93 Z1498 93),Z4915,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2253,Z5671,Z2253,Z2253⟩,⟨Z2877,(R Z6835 u92 92),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3216,(R Z7096 u92 92),(R u65 Z24 65)⟩,⟨Z936,Z4094,Z7836,Z936⟩,⟨(R u103 Z1796 103),Z5108,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u16 Z2444 16),Z6032,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3417,Z7325,(R u1 Z195 1)⟩,⟨(R Z1171 u24 24),Z4354,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1936,Z5443,Z1936,Z1936⟩,⟨(R u49 Z2579 49),Z6448,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z477,Z3620,(R Z7541 u104 104),Z477⟩,⟨Z1369,Z4556,Z1369,Z1369⟩,⟨Z2170,Z5571,Z2170,Z2170⟩,⟨Z2791,Z6730,Z2791,Z2791⟩⟩,⟨⟨Z581,Z3793,(R Z7712 u92 92),Z581⟩,⟨(R u93 Z1531 93),Z4970,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u124 Z2278 124),Z5718,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u62 Z2953 62),(R Z6856 u104 104),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u62 Z3266 62),Z7187,(R u1 Z41 1)⟩,⟨(R u20 Z997 20),Z4131,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1827,Z5133,Z1827,Z1827⟩,⟨(R u49 Z2492 49),Z6148,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3470,(R Z7372 u104 104),(R u72 Z277 72)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z4435,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R Z1971 u104 104),Z5474,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2628,Z6534,Z2628,Z2628⟩⟩,⟨⟨Z500,Z3663,Z7560,Z500⟩,⟨(R Z1407 u92 92),Z4608,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2189,Z5604,Z2189,Z2189⟩,⟨Z2820,Z6763,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3830,Z7736,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),Z4992,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2313 109),Z5756,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3017,Z6880,Z3017,Z3017⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3309 124),(R Z7241 u92 92),Z88⟩,⟨(R u93 Z1070 93),Z4162,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5158,Z1847,Z1847⟩,⟨(R u113 Z2515 113),(R Z6370 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3530,Z7496,(R u15 Z314 15)⟩,⟨(R u93 Z1292 93),Z4487,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z5512,Z2041,Z2041⟩,⟨(R u113 Z2708 113),Z6588,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3708,Z7594,(R u15 Z525 15)⟩,⟨(R u29 Z1474 29),Z4696,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2232,Z5639,Z2232,Z2232⟩,⟨Z2845,Z6803,Z2845,Z2845⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z3868,Z7765,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5016,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2330 45),Z5807,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3035 124),Z6961,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u124 (R Z3104 u92 92) 124),Z7082,(R u1 Z7 1)⟩,⟨(R u20 Z897 20),Z4064,(R Z7807 u104 104),(R u20 Z897 20)⟩,⟨Z1757,Z5091,Z1757,Z1757⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5992,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨Z141,Z3352,Z7307,Z141⟩,⟨(R u88 Z1132 88),Z4327,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1905 109),Z5424,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2552 113),Z6422,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3578,Z7528,(R u65 Z441 65)⟩,⟨Z1353,Z4533,Z1353,Z1353⟩,⟨Z2138,Z5545,Z2138,Z2138⟩,⟨Z2770,Z6660,Z2770,Z2770⟩⟩,⟨⟨Z569,Z3758,(R Z7691 u92 92),Z569⟩,⟨(R u29 Z1502 29),Z4952,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2263 u60 60),Z5689,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2887 u104 104),(R Z6840 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3237 u61 61),(R Z7127 u92 92),(R u65 Z28 65)⟩,⟨Z954,Z4102,Z7845,Z954⟩,⟨(R u103 Z1809 103),Z5114,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u16 Z2455 16),Z6068,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z244,Z3432,(R Z7347 u92 92),Z244⟩,⟨(R u88 Z1178 88),Z4378,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1945,Z5450,Z1945,Z1945⟩,⟨(R u49 Z2589 49),(R Z6500 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z481,Z3637,(R Z7545 u104 104),Z481⟩,⟨Z1380,Z4571,Z1380,Z1380⟩,⟨Z2177,Z5577,Z2177,Z2177⟩,⟨Z2802,Z6747,Z2802,Z2802⟩⟩,⟨⟨Z585,Z3801,(R Z7718 u92 92),Z585⟩,⟨Z1553,Z4975,Z1553,Z1553⟩,⟨Z2283,Z5724,Z2283,Z2283⟩,⟨(R Z2970 u60 60),Z6863,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3273,Z7206,(R u1 Z45 1)⟩,⟨(R u20 Z1004 20),Z4139,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1831,Z5139,Z1831,Z1831⟩,⟨(R u49 Z2500 49),(R Z6192 u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3488,Z7383,(R u72 Z284 72)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z4450,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z1975,Z5480,Z1975,Z1975⟩,⟨Z2660,Z6546,Z2660,Z2660⟩⟩,⟨⟨Z504,Z3671,(R Z7579 u92 92),Z504⟩,⟨(R Z1411 u92 92),Z4655,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2199,Z5612,Z2199,Z2199⟩,⟨(R u103 Z2827 103),Z6774,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z682 16),Z3845,(R Z7743 u104 104),(R u16 Z682 16)⟩,⟨(R u93 Z1594 93),Z4998,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2317 109),Z5770,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3021 u60 60),(R Z6921 u92 92),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3318,Z7248,(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z4167,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5164,Z1854,Z1854⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3538,(R Z7512 u92 92),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1309,Z4498,Z1309,Z1309⟩,⟨(R Z2051 u39 39),Z5517,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2720 113),(R Z6604 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z541,Z3718,(R Z7607 u104 104),Z541⟩,⟨(R u93 Z1485 93),Z4708,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2237,Z5649,Z2237,Z2237⟩,⟨Z2854,(R Z6810 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z789 16),Z3876,(R Z7771 u104 104),(R u16 Z789 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5023,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2334 45),Z5839,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3051,(R Z6991 u92 92),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u62 Z3169 62),(R Z7087 u104 104),(R u1 Z15 1)⟩,⟨Z926,Z4077,(R Z7814 u104 104),Z926⟩,⟨Z1762,Z5096,Z1762,Z1762⟩,⟨(R u109 Z2409 109),Z6006,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3375,(R Z7312 u104 104),(R u72 Z174 72)⟩,⟨(R u88 Z1137 88),Z4335,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1917 109),Z5430,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z459,Z3594,Z7532,Z459⟩,⟨(R Z1357 u92 92),Z4538,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2152,Z5552,Z2152,Z2152⟩,⟨(R Z2781 u126 126),Z6676,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z573,Z3763,(R Z7699 u92 92),Z573⟩,⟨(R u29 Z1506 29),Z4957,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2269,Z5701,Z2269,Z2269⟩,⟨(R u49 Z2908 49),Z6845,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3255,Z7158,(R u65 Z32 65)⟩,⟨(R Z983 u84 84),Z4106,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1819,Z5120,Z1819,Z1819⟩,⟨(R Z2482 u104 104),Z6080,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z264,Z3455,(R Z7352 u92 92),Z264⟩,⟨(R u88 Z1183 88),Z4403,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1949,Z5458,Z1949,Z1949⟩,⟨(R u113 Z2603 113),(R Z6512 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z489,Z3644,Z7549,Z489⟩,⟨Z1384,Z4588,Z1384,Z1384⟩,⟨Z2181,Z5591,Z2181,Z2181⟩,⟨(R Z2810 u39 39),(R Z6753 u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z600,Z3821,(R Z7725 u92 92),Z600⟩,⟨(R u29 Z1557 29),Z4981,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u124 Z2287 124),Z5737,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z2987 124),Z6869,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3295 124),Z7212,(R u65 Z65 65)⟩,⟨(R (R u20 Z1011 20) u24 24),Z4147,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1835,Z5144,Z1835,Z1835⟩,⟨(R u113 Z2507 113),Z6272,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3503,Z7390,(R u72 Z288 72)⟩,⟨(R u29 Z1260 29),Z4455,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2021 103),Z5494,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2668 124),Z6556,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z508,Z3677,(R Z7583 u92 92),Z508⟩,⟨(R u20 Z1418 20),Z4671,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2211,Z5620,Z2211,Z2211⟩,⟨Z2831,Z6793,Z2831,Z2831⟩⟩,⟨⟨(R Z719 u80 80),Z3850,Z7751,(R Z719 u80 80)⟩,⟨(R u16 Z1625 16),Z5005,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2321 109),Z5779,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3026 124),Z6950,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3323,Z7256,(R u1 Z103 1)⟩,⟨Z1105,Z4172,Z1105,Z1105⟩,⟨Z1864,Z5177,Z1864,Z1864⟩,⟨(R u49 Z2524 49),Z6386,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3559,(R Z7516 u92 92),(R u103 Z342 103)⟩,⟨Z1317,Z4515,Z1317,Z1317⟩,⟨(R (R Z2055 u8 8) u39 39),Z5525,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2737,(R Z6612 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z548,Z3725,Z7613,Z548⟩,⟨(R u93 Z1489 93),Z4906,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,Z5657,Z2241,Z2241⟩,⟨(R Z2865 u24 24),Z6815,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z3880,Z7781,(R u16 (R Z803 u8 8) 16)⟩,⟨Z1729,Z5037,Z1729,Z1729⟩,⟨(R u45 Z2338 45),Z5853,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3083 124),Z7000,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u62 (R Z3181 u61 61) 62),Z7091,(R u65 Z20 65)⟩,⟨(R Z931 u84 84),Z4082,Z7826,(R Z931 u84 84)⟩,⟨(R Z1787 u39 39),Z5102,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 Z2420 109),Z6016,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z182,Z3385,Z7317,Z182⟩,⟨Z1164,Z4349,Z1164,Z1164⟩,⟨Z1928,Z5436,Z1928,Z1928⟩,⟨Z2575,Z6438,Z2575,Z2575⟩⟩,⟨⟨Z471,Z3614,Z7536,Z471⟩,⟨Z1362,Z4551,Z1362,Z1362⟩,⟨Z2159,Z5558,Z2159,Z2159⟩,⟨(R Z2785 u126 126),Z6684,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z577 16),Z3771,(R (R Z7705 u92 92) u104 104),(R u16 Z577 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z4965,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u124 Z2274 124),Z5711,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u113 Z2934 113),Z6850,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3260,Z7174,(R u1 Z37 1)⟩,⟨Z988,Z4118,Z988,Z988⟩,⟨Z1823,Z5126,Z1823,Z1823⟩,⟨(R (R Z2486 u80 80) u104 104),Z6100,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R Z269 u8 8),Z3462,Z7361,(R Z269 u8 8)⟩,⟨(R u88 Z1229 88),Z4423,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1967,Z5464,Z1967,Z1967⟩,⟨(R u113 Z2614 113),(R Z6524 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z496,Z3651,Z7555,Z496⟩,⟨Z1401,Z4603,Z1401,Z1401⟩,⟨Z2185,Z5599,Z2185,Z2185⟩,⟨(R u103 Z2816 103),Z6757,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3825,(R Z7731 u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z4986,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2302 45),Z5743,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,Z6875,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3299,Z7221,(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z4152,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1839,Z5151,Z1839,Z1839⟩,⟨(R u113 Z2511 113),(R Z6360 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3510,Z7492,Z292⟩,⟨Z1278,Z4474,Z1278,Z1278⟩,⟨(R (R u103 Z2026 103) u104 104),Z5502,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u49 Z2682 49),Z6576,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3692,(R Z7587 u92 92),Z512⟩,⟨(R u20 Z1430 20),Z4691,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2223,Z5633,Z2223,Z2223⟩,⟨Z2840,Z6799,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z3856,Z7759,(R u16 (R u15 Z729 15) 16)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5011,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u109 Z2325 109),Z5798,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3031 124),Z6954,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,(R Z7266 u104 104),(R u65 Z117 65)⟩,⟨(R Z1118 u24 24),Z4176,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1868,Z5183,Z1868,Z1868⟩,⟨(R u49 Z2528 49),Z6400,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3564,(R Z7520 u92 92),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1327,Z4519,Z1327,Z1327⟩,⟨(R u45 Z2089 45),Z5533,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u62 Z2748 62),Z6632,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z560 u79 79),Z3730,Z7621,(R Z560 u79 79)⟩,⟨(R u93 Z1493 93),Z4910,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2246,Z5663,Z2246,Z2246⟩,⟨(R u88 Z2870 88),(R (R Z6831 u92 92) u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3884,Z7790,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5043,Z1735,Z1735⟩,⟨(R u109 Z2359 109),Z5956,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3090 124),Z7017,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 (R Z3101 u92 92) 124),Z7039,(R u1 Z4 1)⟩,⟨Z883,Z4052,(R Z7800 u104 104),Z883⟩,⟨Z1751,Z5088,Z1751,Z1751⟩,⟨Z2382,Z5980,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z128 65),Z3337,Z7284,(R u65 Z128 65)⟩,⟨(R u88 Z1124 88),Z4323,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u45 Z1880 45),Z5420,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2549 113),Z6416,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3574,Z7525,(R Z429 u13 13)⟩,⟨Z1333,Z4530,Z1333,Z1333⟩,⟨(R u109 Z2122 109),Z5541,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2757,Z6652,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z566 16),Z3739,Z7631,(R u16 Z566 16)⟩,⟨(R u93 Z1499 93),Z4916,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2255,Z5675,Z2255,Z2255⟩,⟨(R u88 Z2879 88),(R Z6836 u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3233 u61 61),(R Z7099 u104 104),(R u65 Z25 65)⟩,⟨(R u20 Z941 20),Z4095,Z7839,(R u20 Z941 20)⟩,⟨(R u103 Z1797 103),Z5109,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2452,Z6036,Z2452,Z2452⟩⟩,⟨⟨(R u1 Z201 1),Z3420,Z7327,(R u1 Z201 1)⟩,⟨(R Z1172 u24 24),Z4355,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1937,Z5444,Z1937,Z1937⟩,⟨(R u49 Z2586 49),(R Z6494 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z478,Z3632,(R Z7542 u104 104),Z478⟩,⟨Z1370,Z4567,Z1370,Z1370⟩,⟨Z2171,Z5572,Z2171,Z2171⟩,⟨Z2792,Z6734,Z2792,Z2792⟩⟩,⟨⟨(R u16 Z582 16),Z3794,(R Z7713 u92 92),(R u16 Z582 16)⟩,⟨(R u93 Z1532 93),Z4972,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u124 Z2280 124),Z5719,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u62 Z2963 62),(R Z6857 u104 104),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u62 Z3267 62),Z7202,(R u1 Z42 1)⟩,⟨(R u20 Z998 20),Z4134,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1828,Z5134,Z1828,Z1828⟩,⟨(R u49 Z2496 49),Z6150,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z281,Z3471,(R Z7376 u104 104),Z281⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4443,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R Z1972 u104 104),Z5475,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u20 Z2647 20),Z6536,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z501,Z3665,Z7563,Z501⟩,⟨(R Z1408 u92 92),Z4619,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2196,Z5607,Z2196,Z2196⟩,⟨(R u103 Z2821 103),(R Z6768 u92 92),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3841,Z7740,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),Z4993,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2314 109),Z5757,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z6887,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3310,(R Z7243 u92 92),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z4163,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5159,Z1848,Z1848⟩,⟨(R u113 Z2516 113),(R Z6372 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3531,Z7497,(R u15 Z317 15)⟩,⟨(R u93 Z1293 93),Z4494,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,Z5514,Z2042,Z2042⟩,⟨(R u113 Z2713 113),Z6592,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3710,Z7596,(R u15 Z530 15)⟩,⟨(R u29 Z1477 29),Z4705,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2233,Z5642,Z2233,Z2233⟩,⟨Z2846,Z6805,Z2846,Z2846⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z3873,Z7767,(R u16 (R u15 Z783 15) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5017,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2331 45),Z5810,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,Z6966,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3147 93) 109),(R Z7084 u92 92),(R u1 Z9 1)⟩,⟨Z900,Z4070,(R Z7809 u104 104),Z900⟩,⟨Z1759,Z5092,Z1759,Z1759⟩,⟨(R u45 Z2394 45),Z5996,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3359,(R Z7309 u92 92),(R u20 Z161 20)⟩,⟨(R u88 Z1133 88),Z4328,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1906 109),Z5425,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2553 113),Z6424,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3589,Z7529,(R u65 Z446 65)⟩,⟨(R Z1354 u92 92),Z4534,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2145,Z5546,Z2145,Z2145⟩,⟨Z2772,Z6664,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z570 16),Z3759,(R Z7692 u92 92),(R u16 Z570 16)⟩,⟨(R u29 Z1503 29),Z4953,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2266 u60 60),Z5693,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2893,Z6841,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3242,(R Z7129 u104 104),(R u65 Z29 65)⟩,⟨Z962,Z4103,Z7848,Z962⟩,⟨(R u103 Z1810 103),Z5116,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2456,(R Z6072 u104 104),Z2456,Z2456⟩⟩,⟨⟨Z247,Z3451,(R Z7348 u92 92),Z247⟩,⟨(R u88 Z1179 88),Z4379,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1946,Z5454,Z1946,Z1946⟩,⟨(R u49 Z2590 49),(R (R Z6504 u92 92) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z483,Z3639,Z7546,Z483⟩,⟨Z1381,Z4572,Z1381,Z1381⟩,⟨Z2178,Z5580,Z2178,Z2178⟩,⟨Z2805,Z6748,Z2805,Z2805⟩⟩,⟨⟨Z589,Z3811,(R Z7722 u92 92),Z589⟩,⟨(R u29 Z1554 29),Z4978,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u124 Z2284 124),Z5732,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z2975 124),Z6864,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 Z3278 62),(R Z7207 u104 104),(R u65 Z62 65)⟩,⟨(R u20 Z1005 20),Z4142,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1832,Z5141,Z1832,Z1832⟩,⟨(R u49 Z2502 49),Z6212,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3495,Z7385,(R u72 Z285 72)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z4451,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R Z1976 u104 104),Z5489,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u124 Z2662 124),Z6548,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z505,Z3672,(R (R Z7580 u92 92) u104 104),Z505⟩,⟨Z1414,Z4656,Z1414,Z1414⟩,⟨Z2205,Z5613,Z2205,Z2205⟩,⟨Z2828,Z6775,Z2828,Z2828⟩⟩,⟨⟨(R Z696 u13 13),Z3847,(R Z7747 u104 104),(R Z696 u13 13)⟩,⟨(R Z1604 u79 79),Z5001,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2318 109),Z5773,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3022 u60 60),Z6946,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3319,(R Z7249 u104 104),(R u1 Z99 1)⟩,⟨Z1091,Z4169,Z1091,Z1091⟩,⟨Z1858,Z5172,Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z6380,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3539,(R Z7513 u92 92),(R u72 Z332 72)⟩,⟨Z1310,Z4511,Z1310,Z1310⟩,⟨(R (R Z2052 u8 8) u39 39),Z5520,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2731,(R Z6606 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z542,Z3719,(R Z7608 u104 104),Z542⟩,⟨(R u93 Z1486 93),Z4718,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2238,Z5653,Z2238,Z2238⟩,⟨(R Z2862 u24 24),Z6811,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u16 Z790 16),Z3877,(R Z7775 u104 104),(R u16 Z790 16)⟩,⟨Z1712,Z5024,Z1712,Z1712⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5843,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3079 124),(R Z6993 u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 Z3172 62),Z7088,(R u1 Z16 1)⟩,⟨Z927,Z4078,(R Z7816 u104 104),Z927⟩,⟨Z1763,Z5097,Z1763,Z1763⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6008,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z176,Z3376,Z7313,Z176⟩,⟨Z1140,Z4336,Z1140,Z1140⟩,⟨Z1924,Z5432,Z1924,Z1924⟩,⟨(R u113 Z2557 113),Z6432,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z465,Z3595,Z7533,Z465⟩,⟨Z1358,Z4539,Z1358,Z1358⟩,⟨Z2156,Z5553,Z2156,Z2156⟩,⟨(R Z2782 u126 126),Z6678,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z574,Z3765,(R Z7700 u92 92),Z574⟩,⟨(R u62 (R u29 Z1507 29) 62),Z4960,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2270,Z5704,Z2270,Z2270⟩,⟨(R Z2916 u61 61),Z6847,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3256,Z7160,(R u65 Z34 65)⟩,⟨(R Z984 u84 84),Z4107,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1820,Z5121,Z1820,Z1820⟩,⟨(R (R Z2483 u80 80) u104 104),Z6082,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z266,Z3456,(R Z7354 u104 104),Z266⟩,⟨(R u88 Z1184 88),Z4404,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1950,Z5459,Z1950,Z1950⟩,⟨(R u113 Z2604 113),(R Z6514 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z491,Z3645,Z7551,Z491⟩,⟨Z1385,Z4595,Z1385,Z1385⟩,⟨Z2182,Z5593,Z2182,Z2182⟩,⟨(R Z2812 u39 39),Z6754,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z606,Z3822,(R Z7726 u92 92),Z606⟩,⟨(R u29 Z1564 29),Z4982,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2288 124),Z5738,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u124 Z2988 124),Z6871,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3296 124),(R Z7216 u92 92),(R u65 Z66 65)⟩,⟨(R (R u20 Z1012 20) u24 24),Z4148,(R (R u20 Z1012 20) u24 24),(R (R u20 Z1012 20) u24 24)⟩,⟨Z1836,Z5147,Z1836,Z1836⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3505,Z7391,(R u72 Z289 72)⟩,⟨(R u29 Z1261 29),Z4467,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2022 103),Z5495,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2671 124),Z6560,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z509,Z3689,(R Z7584 u92 92),Z509⟩,⟨(R u20 Z1421 20),Z4675,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2212,Z5621,Z2212,Z2212⟩,⟨(R u103 Z2832 103),(R Z6795 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z720 u80 80),Z3852,Z7752,(R Z720 u80 80)⟩,⟨(R Z1628 u24 24),Z5006,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2322 109),Z5782,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3028 124),(R Z6951 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3324,(R Z7257 u104 104),(R u1 Z104 1)⟩,⟨Z1114,Z4173,Z1114,Z1114⟩,⟨(R Z1865 u104 104),Z5178,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2525 49),Z6392,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3560,(R Z7517 u92 92),(R u103 Z345 103)⟩,⟨Z1321,Z4516,Z1321,Z1321⟩,⟨(R Z2056 u8 8),Z5527,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u62 Z2742 62),(R Z6616 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z554,Z3726,Z7615,Z554⟩,⟨(R u93 Z1490 93),Z4907,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2242,Z5658,Z2242,Z2242⟩,⟨(R Z2866 u24 24),Z6817,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3881,Z7786,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,Z5038,Z1730,Z1730⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5856,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u124 Z3084 124),Z7002,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 (R Z3182 u61 61) 62),Z7092,(R u65 Z21 65)⟩,⟨(R Z932 u84 84),Z4086,Z7829,(R Z932 u84 84)⟩,⟨(R Z1788 u39 39),Z5104,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6020,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3390,Z7318,(R u72 Z185 72)⟩,⟨Z1167,Z4350,Z1167,Z1167⟩,⟨Z1930,Z5438,Z1930,Z1930⟩,⟨(R u49 Z2576 49),Z6440,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z472,Z3615,Z7538,Z472⟩,⟨Z1363,Z4552,Z1363,Z1363⟩,⟨Z2161,Z5566,Z2161,Z2161⟩,⟨(R Z2786 u126 126),Z6688,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u16 Z578 16),Z3773,(R (R Z7707 u92 92) u104 104),(R u16 Z578 16)⟩,⟨(R u93 Z1527 93),Z4966,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2275,Z5712,Z2275,Z2275⟩,⟨Z2942,Z6851,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3261,(R Z7177 u92 92),(R u1 Z38 1)⟩,⟨(R u20 Z991 20),Z4119,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1824,Z5127,Z1824,Z1824⟩,⟨(R (R Z2487 u80 80) u104 104),Z6120,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z270 u8 8),Z3463,Z7363,(R Z270 u8 8)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4426,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1968,Z5468,Z1968,Z1968⟩,⟨(R u113 Z2615 113),(R Z6528 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z497,Z3652,Z7556,Z497⟩,⟨Z1403,Z4604,Z1403,Z1403⟩,⟨Z2186,Z5601,Z2186,Z2186⟩,⟨Z2817,Z6758,Z2817,Z2817⟩⟩,⟨⟨(R Z615 u92 92),Z3826,(R Z7733 u104 104),(R Z615 u92 92)⟩,⟨(R u29 Z1568 29),Z4987,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2303 45),Z5746,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3011,Z6876,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3300,Z7222,(R u65 Z70 65)⟩,⟨(R u29 Z1050 29),Z4154,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1840,Z5152,Z1840,Z1840⟩,⟨(R u113 Z2512 113),Z6364,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3512,(R Z7493 u104 104),Z293⟩,⟨(R u93 Z1281 93),Z4475,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5505,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u49 Z2687 49),Z6578,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3694,(R Z7589 u104 104),(R u15 Z518 15)⟩,⟨(R u29 Z1469 29),Z4693,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2224,Z5634,Z2224,Z2224⟩,⟨Z2841,Z6800,Z2841,Z2841⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z3857,Z7761,(R u15 (R Z750 u13 13) 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5012,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2326 109),Z5801,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3032 124),Z6955,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,(R Z7267 u104 104),(R u65 Z118 65)⟩,⟨(R Z1119 u24 24),Z4186,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1869 u104 104),Z5186,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2530 49),(R Z6406 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3566,(R Z7521 u92 92),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1328,Z4520,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z5535,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2749 62),Z6634,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z561 u79 79),Z3733,Z7622,(R Z561 u79 79)⟩,⟨(R u93 Z1494 93),Z4911,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2247,Z5666,Z2247,Z2247⟩,⟨Z2871,(R Z6832 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3885,Z7791,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5046,Z1736,Z1736⟩,⟨(R u109 Z2360 109),Z5960,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3092 124),Z7021,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R Z3102 u92 92) 124),Z7054,(R u1 Z5 1)⟩,⟨(R u20 Z894 20),Z4062,(R Z7802 u104 104),(R u20 Z894 20)⟩,⟨Z1755,Z5089,Z1755,Z1755⟩,⟨(R u45 Z2383 45),(R Z5986 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3339,Z7285,(R u65 Z129 65)⟩,⟨(R u88 Z1125 88),Z4325,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1894 u39 39),Z5421,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2550 113),(R Z6418 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3575,Z7526,(R u65 Z434 65)⟩,⟨Z1341,Z4531,Z1341,Z1341⟩,⟨Z2133,Z5542,Z2133,Z2133⟩,⟨Z2763,Z6654,Z2763,Z2763⟩⟩,⟨⟨Z567,Z3741,(R Z7688 u92 92),Z567⟩,⟨Z1500,Z4917,Z1500,Z1500⟩,⟨Z2257,Z5676,Z2257,Z2257⟩,⟨(R u88 Z2881 88),(R Z6838 u92 92),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3234 u61 61),(R Z7122 u92 92),(R u65 Z26 65)⟩,⟨(R u20 Z943 20),Z4096,Z7843,(R u20 Z943 20)⟩,⟨(R u103 Z1798 103),Z5110,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u16 Z2453 16),Z6052,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3427,(R Z7344 u92 92),(R u65 Z221 65)⟩,⟨(R Z1173 u24 24),Z4356,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1940,Z5445,Z1940,Z1940⟩,⟨(R u49 Z2587 49),(R Z6496 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z479,Z3633,(R Z7543 u104 104),Z479⟩,⟨Z1375,Z4569,Z1375,Z1375⟩,⟨Z2172,Z5573,Z2172,Z2172⟩,⟨Z2794,(R Z6737 u92 92),Z2794,Z2794⟩⟩,⟨⟨(R u16 Z583 16),Z3795,(R Z7715 u92 92),(R u16 Z583 16)⟩,⟨(R u93 Z1534 93),Z4973,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2281,Z5720,Z2281,Z2281⟩,⟨(R u62 Z2964 62),(R Z6858 u104 104),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u62 Z3268 62),(R Z7204 u92 92),(R u1 Z43 1)⟩,⟨(R u20 Z999 20),Z4135,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1829,Z5137,Z1829,Z1829⟩,⟨(R u49 Z2498 49),Z6152,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z282,Z3472,Z7378,Z282⟩,⟨(R u88 Z1242 88),Z4447,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z1973 u104 104),Z5476,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2649 u60 60),(R Z6540 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z502,Z3668,Z7565,Z502⟩,⟨(R Z1409 u92 92),Z4620,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2197,Z5608,Z2197,Z2197⟩,⟨Z2822,(R Z6771 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3842,(R Z7741 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z4996,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2315 109),Z5760,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3019,Z6903,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3314 u126 126),(R Z7245 u92 92),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z4164,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z5160,Z1852,Z1852⟩,⟨(R u113 Z2517 113),Z6374,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3533,Z7498,(R (R Z323 u8 8) u39 39)⟩,⟨Z1304,Z4495,Z1304,Z1304⟩,⟨Z2044,Z5515,Z2044,Z2044⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3715,Z7602,(R u15 Z531 15)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z4706,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2235,Z5643,Z2235,Z2235⟩,⟨Z2848,(R Z6807 u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z3874,(R Z7769 u104 104),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5020,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5813,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3043,Z6970,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3150 93) 109),Z7085,(R u1 Z11 1)⟩,⟨Z901,Z4071,(R Z7810 u104 104),Z901⟩,⟨Z1760,Z5093,Z1760,Z1760⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6000 u104 104),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3372,Z7310,(R Z163 u8 8)⟩,⟨(R u88 Z1134 88),Z4331,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5426,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3591,Z7530,(R u65 Z447 65)⟩,⟨(R Z1355 u92 92),Z4535,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2150,Z5547,Z2150,Z2150⟩,⟨Z2773,Z6668,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z571 16),Z3761,(R Z7694 u92 92),(R u16 Z571 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z4955,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2267 u60 60),Z5694,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u49 Z2895 49),Z6842,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3244,Z7136,(R u65 Z30 65)⟩,⟨Z979,Z4104,Z979,Z979⟩,⟨Z1815,Z5117,Z1815,Z1815⟩,⟨Z2467,Z6074,Z2467,Z2467⟩⟩,⟨⟨Z255,Z3452,(R Z7349 u92 92),Z255⟩,⟨(R u88 Z1180 88),Z4401,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1947,Z5455,Z1947,Z1947⟩,⟨(R u49 Z2591 49),(R Z6508 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z486,Z3641,Z7547,Z486⟩,⟨Z1382,Z4576,Z1382,Z1382⟩,⟨Z2179,Z5583,Z2179,Z2179⟩,⟨(R Z2808 u39 39),Z6750,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z593,Z3813,(R Z7723 u92 92),Z593⟩,⟨(R u29 Z1555 29),Z4979,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2285 124),Z5733,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z2976 124),Z6866,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u62 Z3279 62),Z7208,(R u65 Z63 65)⟩,⟨(R u20 Z1009 20),Z4143,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1833,Z5142,Z1833,Z1833⟩,⟨(R u49 Z2505 49),Z6214,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3496,Z7387,(R u72 Z286 72)⟩,⟨Z1254,Z4452,Z1254,Z1254⟩,⟨(R u103 Z2016 103),Z5490,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z2665 124),Z6550,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z506,Z3674,(R Z7581 u92 92),Z506⟩,⟨(R u20 Z1415 20),Z4658,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2209,Z5616,Z2209,Z2209⟩,⟨(R u103 Z2829 103),Z6776,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z715,Z3848,Z7748,Z715⟩,⟨Z1606,Z5002,Z1606,Z1606⟩,⟨(R u109 Z2319 109),Z5774,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3023 u60 60),(R Z6948 u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,Z7251,(R u1 Z100 1)⟩,⟨Z1095,Z4170,Z1095,Z1095⟩,⟨Z1859,Z5173,Z1859,Z1859⟩,⟨Z2522,Z6382,Z2522,Z2522⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3540,(R (R Z7514 u92 92) u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1311,Z4513,Z1311,Z1311⟩,⟨(R (R Z2053 u8 8) u39 39),Z5521,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2734,(R Z6608 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z546,Z3721,(R Z7611 u104 104),Z546⟩,⟨(R u93 Z1487 93),Z4719,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2239,Z5654,Z2239,Z2239⟩,⟨(R Z2863 u24 24),Z6812,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u16 Z793 16),Z3878,Z7776,(R u16 Z793 16)⟩,⟨Z1723,Z5025,Z1723,Z1723⟩,⟨(R u45 Z2336 45),Z5846,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3080 124),Z6994,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 (R Z3179 u61 61) 62),Z7089,(R u1 Z18 1)⟩,⟨Z929,Z4079,Z7823,Z929⟩,⟨Z1765,Z5098,Z1765,Z1765⟩,⟨(R u109 Z2411 109),Z6010,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3380,Z7314,(R u72 Z178 72)⟩,⟨Z1146,Z4343,Z1146,Z1146⟩,⟨Z1925,Z5433,Z1925,Z1925⟩,⟨(R u113 Z2558 113),Z6434,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z466,Z3596,Z7534,Z466⟩,⟨(R Z1359 u92 92),Z4540,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2157,Z5554,Z2157,Z2157⟩,⟨Z2783,Z6680,Z2783,Z2783⟩⟩,⟨⟨Z575,Z3767,(R Z7702 u92 92),Z575⟩,⟨(R u29 Z1508 29),Z4961,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 Z2271 124),Z5708,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u113 Z2921 113),(R Z6848 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,Z3258,Z7165,Z35⟩,⟨(R Z985 u84 84),Z4108,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1821,Z5122,Z1821,Z1821⟩,⟨(R Z2484 u80 80),Z6084,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z267,Z3458,Z7355,Z267⟩,⟨Z1193,Z4406,Z1193,Z1193⟩,⟨Z1956,Z5460,Z1956,Z1956⟩,⟨(R u113 Z2605 113),(R Z6516 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z492,Z3647,Z7552,Z492⟩,⟨Z1386,Z4599,Z1386,Z1386⟩,⟨Z2183,Z5594,Z2183,Z2183⟩,⟨(R Z2813 u39 39),Z6755,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3823,(R Z7729 u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z4984,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2290,Z5739,Z2290,Z2290⟩,⟨Z2992,Z6873,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3297 124),Z7217,(R u65 Z67 65)⟩,⟨(R (R u20 Z1014 20) u24 24),Z4150,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1837,Z5148,Z1837,Z1837⟩,⟨(R u113 Z2509 113),Z6352,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3508,(R Z7490 u92 92),Z290⟩,⟨(R u29 Z1266 29),Z4470,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5498,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2677 u84 84),Z6568,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z510,Z3690,(R Z7585 u92 92),Z510⟩,⟨(R u20 Z1424 20),Z4676,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2215,Z5624,Z2215,Z2215⟩,⟨(R u103 Z2833 103),Z6796,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z721 u80 80),Z3854,Z7753,(R Z721 u80 80)⟩,⟨(R u88 Z1641 88),Z5007,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2323 109),Z5785,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3029 124),Z6952,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,Z7260,(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),Z4174,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1866 u104 104),Z5179,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2526 49),Z6394,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3561,(R Z7518 u92 92),(R u72 Z380 72)⟩,⟨Z1322,Z4517,Z1322,Z1322⟩,⟨Z2083,Z5528,Z2083,Z2083⟩,⟨(R u62 Z2743 62),(R Z6620 u104 104),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z558,Z3727,Z7617,Z558⟩,⟨(R u93 Z1491 93),Z4908,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2243,Z5659,Z2243,Z2243⟩,⟨Z2867,(R Z6829 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3882,Z7788,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z5041,Z1733,Z1733⟩,⟨(R u109 Z2356 109),Z5859,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3086 124),(R Z7009 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 (R Z3183 u61 61) 62),Z7093,(R u65 Z22 65)⟩,⟨(R Z933 u84 84),Z4087,Z7831,(R Z933 u84 84)⟩,⟨Z1789,Z5105,Z1789,Z1789⟩,⟨Z2435,Z6024,Z2435,Z2435⟩⟩,⟨⟨(R Z191 u84 84),Z3403,Z7319,(R Z191 u84 84)⟩,⟨(R Z1169 u24 24),Z4351,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1931,Z5439,Z1931,Z1931⟩,⟨(R u49 Z2577 49),Z6442,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z475,Z3617,(R Z7539 u104 104),Z475⟩,⟨Z1364,Z4554,Z1364,Z1364⟩,⟨Z2162,Z5567,Z2162,Z2162⟩,⟨Z2787,Z6725,Z2787,Z2787⟩⟩,⟨⟨Z579,Z3774,(R (R Z7709 u92 92) u104 104),Z579⟩,⟨(R u93 Z1528 93),Z4968,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u124 Z2276 124),Z5713,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z2946,Z6853,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3263,(R Z7180 u104 104),(R u1 Z39 1)⟩,⟨(R u20 Z992 20),Z4120,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1825,Z5128,Z1825,Z1825⟩,⟨(R u49 Z2490 49),(R Z6126 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3464,(R Z7370 u104 104),(R u72 Z275 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4427,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1969,Z5469,Z1969,Z1969⟩,⟨(R u113 Z2616 113),(R Z6530 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z498,Z3653,Z7558,Z498⟩,⟨Z1404,Z4606,Z1404,Z1404⟩,⟨Z2187,Z5602,Z2187,Z2187⟩,⟨Z2818,Z6759,Z2818,Z2818⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3827,Z7734,(R (R Z616 u80 80) u92 92)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z4990,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2306 45),Z5749,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3012,Z6877,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3307 124),Z7224,(R u65 Z71 65)⟩,⟨(R u29 Z1051 29),Z4155,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1843,Z5153,Z1843,Z1843⟩,⟨(R u113 Z2513 113),Z6366,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z298,Z3527,Z7494,Z298⟩,⟨(R u93 Z1286 93),Z4478,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5510,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u49 Z2693 49),Z6580,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3696,Z7590,(R u15 Z519 15)⟩,⟨(R u29 Z1470 29),Z4694,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,Z5637,Z2229,Z2229⟩,⟨Z2842,Z6801,Z2842,Z2842⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z3861,Z7762,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5014,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2328 109),Z5803,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3033 124),Z6958,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3331,Z7273,(R u65 Z125 65)⟩,⟨Z1120,Z4187,Z1120,Z1120⟩,⟨(R Z1870 u104 104),Z5189,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2531 49),(R Z6408 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3568,Z7522,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1329,Z4526,Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z5536,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2750,Z6636,Z2750,Z2750⟩⟩,⟨⟨(R Z563 u79 79),Z3735,Z7624,(R Z563 u79 79)⟩,⟨(R u93 Z1495 93),Z4912,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2249,Z5667,Z2249,Z2249⟩,⟨(R u88 Z2873 88),(R Z6833 u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3886,Z7795,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5047,Z1737,Z1737⟩,⟨(R u109 Z2362 109),Z5974,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3095 124),Z7026,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 (R Z3103 u92 92) 124),(R Z7057 u92 92),(R u1 Z6 1)⟩,⟨(R u20 Z896 20),Z4063,(R Z7803 u104 104),(R u20 Z896 20)⟩,⟨Z1756,Z5090,Z1756,Z1756⟩,⟨(R u45 Z2385 45),(R Z5988 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3351,Z7286,(R u65 Z130 65)⟩,⟨Z1131,Z4326,Z1131,Z1131⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5422,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2551 113),(R Z6420 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3577,Z7527,(R u65 Z440 65)⟩,⟨Z1350,Z4532,Z1350,Z1350⟩,⟨Z2136,Z5544,Z2136,Z2136⟩,⟨Z2764,Z6656,Z2764,Z2764⟩⟩,⟨⟨Z568,Z3756,(R Z7690 u92 92),Z568⟩,⟨(R u29 Z1501 29),Z4920,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2260,Z5688,Z2260,Z2260⟩,⟨(R u88 Z2884 88),Z6839,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3235 u61 61),(R Z7123 u92 92),(R u65 Z27 65)⟩,⟨Z953,Z4099,Z7844,Z953⟩,⟨(R u103 Z1808 103),Z5111,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u16 Z2454 16),Z6064,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3430,(R (R Z7345 u92 92) u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1175 88),Z4367,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1943,Z5449,Z1943,Z1943⟩,⟨(R u49 Z2588 49),(R Z6498 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z480,Z3635,(R Z7544 u104 104),Z480⟩,⟨Z1376,Z4570,Z1376,Z1376⟩,⟨Z2176,Z5576,Z2176,Z2176⟩,⟨Z2796,Z6742,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z584 16),Z3799,(R Z7717 u92 92),(R u16 Z584 16)⟩,⟨(R Z1552 u126 126),Z4974,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u124 Z2282 124),Z5721,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u62 Z2965 62),(R Z6862 u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3272,Z7205,(R u1 Z44 1)⟩,⟨(R u20 Z1003 20),Z4138,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1830,Z5138,Z1830,Z1830⟩,⟨(R u49 Z2499 49),Z6180,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z283,Z3473,Z7382,Z283⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4449,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R Z1974 u104 104),Z5477,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u124 Z2659 124),Z6544,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z503,Z3670,(R Z7578 u92 92),Z503⟩,⟨(R Z1410 u92 92),Z4651,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2198,Z5610,Z2198,Z2198⟩,⟨(R u103 Z2823 103),Z6772,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z671,Z3843,(R Z7742 u104 104),Z671⟩,⟨(R u93 Z1592 93),Z4997,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2316 109),Z5769,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3020 u60 60),Z6918,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,(R Z7247 u92 92),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z4166,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5161,Z1853,Z1853⟩,⟨(R u113 Z2518 113),Z6376,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3536,Z7500,(R u72 Z329 72)⟩,⟨Z1307,Z4496,Z1307,Z1307⟩,⟨Z2047,Z5516,Z2047,Z2047⟩,⟨(R u113 Z2719 113),Z6600,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z536,Z3716,(R Z7606 u104 104),Z536⟩,⟨(R u93 Z1484 93),Z4707,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2236,Z5646,Z2236,Z2236⟩,⟨Z2852,Z6808,Z2852,Z2852⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z3875,(R Z7770 u104 104),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5022,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2333 45),Z5838,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3044,(R Z6987 u92 92),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3151 93) 109),Z7086,(R u1 Z12 1)⟩,⟨Z908,Z4075,(R Z7811 u104 104),Z908⟩,⟨Z1761,Z5095,Z1761,Z1761⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6004,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3373,Z7311,(R u72 Z172 72)⟩,⟨(R u88 Z1136 88),Z4334,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5427,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z455,Z3593,(R Z7531 u104 104),Z455⟩,⟨(R Z1356 u92 92),Z4536,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2151,Z5550,Z2151,Z2151⟩,⟨Z2779,Z6672,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z572 16),Z3762,(R Z7696 u92 92),(R u16 Z572 16)⟩,⟨(R u29 Z1505 29),Z4956,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2268 u60 60),Z5698,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u49 Z2902 49),Z6843,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3246,(R Z7147 u104 104),(R u65 Z31 65)⟩,⟨Z980,Z4105,Z980,Z980⟩,⟨Z1818,Z5118,Z1818,Z1818⟩,⟨Z2473,Z6076,Z2473,Z2473⟩⟩,⟨⟨Z257,Z3454,(R Z7351 u92 92),Z257⟩,⟨(R u88 Z1181 88),Z4402,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1948,Z5457,Z1948,Z1948⟩,⟨(R u113 Z2602 113),(R Z6510 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z488,Z3642,Z7548,Z488⟩,⟨Z1383,Z4587,Z1383,Z1383⟩,⟨Z2180,Z5589,Z2180,Z2180⟩,⟨Z2809,Z6751,Z2809,Z2809⟩⟩,⟨⟨Z595,Z3818,(R Z7724 u92 92),Z595⟩,⟨(R u29 (R u15 Z1556 15) 29),Z4980,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2286,Z5734,Z2286,Z2286⟩,⟨(R u124 Z2986 124),Z6868,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u62 Z3280 62),Z7209,(R u65 Z64 65)⟩,⟨(R (R u20 Z1010 20) u24 24),Z4146,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1834,Z5143,Z1834,Z1834⟩,⟨(R u113 Z2506 113),Z6224,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3501,Z7388,(R u72 Z287 72)⟩,⟨(R u29 Z1255 29),Z4454,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2020 103),Z5493,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2666,Z6552,Z2666,Z2666⟩⟩,⟨⟨Z507,Z3675,(R Z7582 u92 92),Z507⟩,⟨Z1416,Z4659,Z1416,Z1416⟩,⟨Z2210,Z5618,Z2210,Z2210⟩,⟨(R u103 Z2830 103),Z6778,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z718 u80 80),Z3849,Z7749,(R Z718 u80 80)⟩,⟨(R u16 Z1618 16),Z5003,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2320 109),Z5775,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3024 u60 60),Z6949,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3321,Z7252,(R u1 Z101 1)⟩,⟨Z1101,Z4171,Z1101,Z1101⟩,⟨Z1860,Z5174,Z1860,Z1860⟩,⟨(R u49 Z2523 49),Z6384,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3542,(R Z7515 u92 92),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1316,Z4514,Z1316,Z1316⟩,⟨(R (R Z2054 u8 8) u39 39),Z5522,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u62 Z2736 62),(R Z6610 u104 104),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z547,Z3722,Z7612,Z547⟩,⟨(R u93 Z1488 93),Z4720,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2240,Z5656,Z2240,Z2240⟩,⟨(R Z2864 u24 24),Z6813,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z796 16),Z3879,Z7777,(R u16 Z796 16)⟩,⟨Z1726,Z5028,Z1726,Z1726⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5849,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 Z3081 124),Z6996,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 (R Z3180 u61 61) 62),Z7090,(R u65 Z19 65)⟩,⟨(R Z930 u84 84),Z4080,Z7825,(R Z930 u84 84)⟩,⟨(R Z1786 u39 39),Z5101,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6012,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3382,Z7316,(R u72 Z180 72)⟩,⟨Z1148,Z4347,Z1148,Z1148⟩,⟨Z1927,Z5434,Z1927,Z1927⟩,⟨Z2574,Z6436,Z2574,Z2574⟩⟩,⟨⟨Z469,Z3613,Z7535,Z469⟩,⟨Z1360,Z4550,Z1360,Z1360⟩,⟨Z2158,Z5555,Z2158,Z2158⟩,⟨(R Z2784 u126 126),Z6682,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 Z576 16),Z3769,(R Z7704 u92 92),(R u16 Z576 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z4962,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2272,Z5710,Z2272,Z2272⟩,⟨(R u113 Z2933 113),Z6849,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3259,Z7166,(R u1 Z36 1)⟩,⟨(R Z986 u84 84),Z4117,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1822,Z5123,Z1822,Z1822⟩,⟨(R (R Z2485 u80 80) u104 104),Z6092,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R Z268 u8 8),Z3460,Z7357,(R Z268 u8 8)⟩,⟨Z1200,Z4422,Z1200,Z1200⟩,⟨Z1957,Z5463,Z1957,Z1957⟩,⟨(R u113 Z2613 113),(R Z6520 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,Z3649,Z7553,Z495⟩,⟨Z1400,Z4602,Z1400,Z1400⟩,⟨Z2184,Z5598,Z2184,Z2184⟩,⟨Z2815,(R Z6756 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z613 u80 80),Z3824,(R Z7730 u92 92),(R Z613 u80 80)⟩,⟨(R u29 Z1566 29),Z4985,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2299 45),Z5742,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2997 u126 126),Z6874,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3298,Z7220,(R u65 Z68 65)⟩,⟨Z1042,Z4151,Z1042,Z1042⟩,⟨Z1838,Z5150,Z1838,Z1838⟩,⟨(R u113 Z2510 113),(R Z6358 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3509,Z7491,Z291⟩,⟨(R u29 Z1267 29),Z4471,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5499,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2681,(R Z6572 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z511,Z3691,(R Z7586 u92 92),Z511⟩,⟨(R u20 Z1427 20),Z4679,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2217,Z5632,Z2217,Z2217⟩,⟨Z2835,(R Z6798 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z722,Z3855,Z7758,Z722⟩,⟨(R u88 Z1647 88),Z5008,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2324 109),Z5797,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3030 124),Z6953,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3326,Z7264,(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),Z4175,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1867 u104 104),Z5182,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2527 49),Z6398,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3563,(R Z7519 u92 92),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1323,Z4518,Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z5532,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2745 62),(R Z6628 u104 104),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z559 u79 79),Z3729,Z7618,(R Z559 u79 79)⟩,⟨(R u93 Z1492 93),Z4909,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2244,Z5662,Z2244,Z2244⟩,⟨Z2868,(R Z6830 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3883,Z7789,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5042,Z1734,Z1734⟩,⟨(R u109 Z2357 109),Z5865,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3089 124),(R Z7011 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,Z7094,(R u65 Z23 65)⟩,⟨Z934,Z4088,Z7835,Z934⟩,⟨(R Z1791 u39 39),Z5106,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u16 Z2442 16),Z6028,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z194,Z3413,(R Z7321 u92 92),Z194⟩,⟨(R Z1170 u24 24),Z4352,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1934,Z5442,Z1934,Z1934⟩,⟨(R u49 Z2578 49),Z6446,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z476,Z3619,(R Z7540 u104 104),Z476⟩,⟨Z1368,Z4555,Z1368,Z1368⟩,⟨Z2164,Z5568,Z2164,Z2164⟩,⟨Z2789,Z6726,Z2789,Z2789⟩⟩,⟨⟨Z580,Z3780,(R (R Z7711 u92 92) u104 104),Z580⟩,⟨(R u93 Z1529 93),Z4969,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2277,Z5716,Z2277,Z2277⟩,⟨(R u62 Z2952 62),Z6855,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3264,Z7183,(R u1 Z40 1)⟩,⟨(R u20 Z993 20),Z4130,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1826,Z5131,Z1826,Z1826⟩,⟨(R u49 Z2491 49),Z6132,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3465,(R Z7371 u104 104),(R u72 Z276 72)⟩,⟨(R u88 Z1236 88),Z4428,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1970,Z5472,Z1970,Z1970⟩,⟨(R u113 Z2617 113),(R Z6532 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z499,Z3656,Z7559,Z499⟩,⟨Z1406,Z4607,Z1406,Z1406⟩,⟨Z2188,Z5603,Z2188,Z2188⟩,⟨(R u103 Z2819 103),Z6761,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3829,Z7735,(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1580 93),Z4991,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5754,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3016,Z6878,Z3016,Z3016⟩⟩⟩,⟨⟨⟨Z87,(R u124 Z3308 124),(R (R Z7240 u92 92) u104 104),Z87⟩,⟨(R u29 Z1057 29),Z4156,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1846,Z5156,Z1846,Z1846⟩,⟨(R u113 Z2514 113),Z6368,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3528,Z7495,Z300⟩,⟨(R u93 Z1287 93),Z4479,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2029 103),Z5511,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2705 u61 61),Z6584,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z522,Z3707,Z7592,Z522⟩,⟨(R u29 Z1473 29),Z4695,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,Z5638,Z2230,Z2230⟩,⟨Z2843,Z6802,Z2843,Z2843⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z3866,Z7763,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5015,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2329,Z5806,Z2329,Z2329⟩,⟨(R u124 Z3034 124),(R Z6960 u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3333,Z7278,(R u65 Z126 65)⟩,⟨(R Z1121 u24 24),Z4319,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1871,Z5418,Z1871,Z1871⟩,⟨(R u49 Z2532 49),Z6412,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z406,Z3570,(R Z7523 u104 104),Z406⟩,⟨Z1330,Z4527,Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z5537,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2752 62),Z6644,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z564 u79 79),Z3737,Z7625,(R Z564 u79 79)⟩,⟨(R u93 Z1497 93),Z4914,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2251,Z5668,Z2251,Z2251⟩,⟨(R u88 Z2875 88),(R Z6834 u92 92),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4050,(R Z7797 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,Z5050,Z1749,Z1749⟩,⟨(R u109 Z2364 109),Z5976,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3099 124),Z7029,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43470 ok43470)
