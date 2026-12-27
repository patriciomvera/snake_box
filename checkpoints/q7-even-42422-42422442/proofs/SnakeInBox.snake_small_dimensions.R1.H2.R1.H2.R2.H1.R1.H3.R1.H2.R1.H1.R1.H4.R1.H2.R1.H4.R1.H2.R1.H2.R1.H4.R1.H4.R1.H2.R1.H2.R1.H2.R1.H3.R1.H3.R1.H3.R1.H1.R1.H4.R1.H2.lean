import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s26567 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 3288653861) (lf 100066161770526) (lf 3288653861) (lf 3288653861)) (node (lf 117111478853765) (lf 1130533259983028262) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 7305793455477668479024) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3342703) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049810447) (lf 7084252369413516525592) (lf 61026049810447) (lf 61026049810447)) (node (lf 1925323) (lf 1044949473161969744) (lf 1925323) (lf 1925323)) (lf 1067481769849749676)) (node (node (lf 99516339626131) (lf 15033720928) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 1130494775062216712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 7674728314962298044424) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443547861)) (node (node (lf 10268885128) (lf 864790095440904244) (lf 10268885128) (lf 10268885128)) (node (lf 499765) (lf 1130493676355878932) (lf 499765) (lf 499765)) (node (lf 6510321749) (lf 7674593222366639472676) (lf 6510321749) (lf 6510321749)) (lf 3162371))) (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 3825606665) (lf 123156845821996) (lf 3825606665) (lf 3825606665)) (node (lf 15503794375) (lf 1062946279485440048) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 1153035862406725688) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781442908838841073806) (lf 6641602571436743295004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 1099008061853302892) (lf 121509793800333) (lf 121509793800333)) (lf 1958063)) (node (node (lf 7822230220957683957892) (lf 918841536568459288) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 1130534357481406472) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 9445669789237164769288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783927)) (node (node (lf 990895282651873420) (lf 1144019869408149568) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 1130534358286712852) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 7305793448880598712356) (lf 6510338135) (lf 6510338135)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3277145) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 129752774836280) (lf 7047028807) (lf 7047028807)) (node (lf 16577798375) (lf 8707800060372300988486) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750407) (lf 13087473688) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 9371900839435329765406) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 8559928836122088685576) (lf 14966907023) (lf 14966907023)) (lf 17248919785)) (node (node (lf 100615582834823) (lf 810734798842003486) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 137998104985612) (lf 4362543157) (lf 4362543157)) (node (lf 1108003719927611542) (lf 9445795892225754628108) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056435)) (node (node (lf 4362313753) (lf 1008923977362178134) (lf 4362313753) (lf 4362313753)) (node (lf 9371810785588483047582) (lf 1130537656955863062) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843297) (lf 792724797640802342) (lf 1843297) (lf 1843297)) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 112163608428616) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 1071964473856475204) (lf 128106595147913) (lf 128106595147913)) (lf 1908937)) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 7896161332227578953792) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712333) (lf 9002758780282980319240) (lf 1712333) (lf 1712333)) (lf 7986913395)) (node (node (lf 1677910037) (lf 878300894926897196) (lf 1677910037) (lf 1677910037)) (node (lf 1564843) (lf 747682759824424974) (lf 1564843) (lf 1564843)) (node (lf 12765570287955020955674) (lf 9445669795834234535956) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 9445881521099197104318)) (node (node (lf 125906229502117) (lf 139648178307096) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 1130533259848810532) (lf 680003) (lf 680003)) (node (lf 942183) (lf 9445624769733565399078) (lf 942183) (lf 942183)) (lf 3457327)))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 3825606695) (lf 116558836432926) (lf 3825606695) (lf 3825606695)) (node (lf 8412670172896167502018) (lf 1130538757541249062) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 8560181059691454447664) (lf 7852630117) (lf 7852630117))) (node (node (lf 109961364447364) (lf 3277173) (lf 109961364447364) (lf 109961364447364)) (node (lf 91277957880799342247591950) (lf 7822131139562495524888) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388872717) (lf 1130534362313244752) (lf 44535388872717) (lf 44535388872717)) (lf 1648386740300103782)) (node (node (lf 99516339658901) (lf 17046683715) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796951) (lf 137997836550152) (lf 31339772796951) (lf 31339772796951)) (node (lf 7852433429) (lf 9002893888271801679880) (lf 7852433429) (lf 7852433429)) (lf 2023543)) (node (node (lf 1286299) (lf 864791194952532022) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 1130500273425743892) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 792723698129174564) (lf 6241820749) (lf 6241820749)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 105564793733166) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 1098975076504469552) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 1108015258624950328) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 8264952078723155656732) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 1130538762238869612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911023)) (node (node (lf 47832447000599) (lf 1008895936929988632) (lf 47832447000599) (lf 47832447000599)) (node (lf 855784546461073558) (lf 1153006725885853704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5839052823) (lf 9076861008551869251592) (lf 5839052823) (lf 5839052823)) (lf 9372058511608756486326)) (node (node (lf 86441664369572064459407374) (lf 918844288233209928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 1130493676490096662) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 9076689887159191650340) (lf 6376054815) (lf 6376054815)) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 109963377180726) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 138005084799032) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 9445804931310846591046) (lf 16040911047) (lf 16040911047))) (node (node (lf 1215997190170861574) (lf 10940039198) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12282405043) (lf 7527172396562072010796) (lf 12282405043) (lf 12282405043)) (node (lf 1071971074081079438) (lf 6493992579054663139336) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 17248919729)) (node (node (lf 118208171532435) (lf 900806791725080606) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 1130512367516958732) (lf 499755) (lf 499755)) (node (lf 5839167513) (lf 9445480641351349747726) (lf 5839167513) (lf 5839167513)) (lf 1711438234930348092)) (node (node (lf 303139) (lf 85772107743256) (lf 303139) (lf 303139)) (node (lf 8657575993) (lf 1130500274499485732) (lf 8657575993) (lf 8657575993)) (node (lf 1056865) (lf 9076590809066900946982) (lf 1056865) (lf 1056865)) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 139651399532616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 1153029265336860699) (lf 128107132035209) (lf 128107132035209)) (lf 9224444023324234301610)) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 9371864833728054919240) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 8560081958509419560968) (lf 14027432137) (lf 14027432137)) (lf 16443662515)) (node (node (lf 3825410071) (lf 918828887084204067) (lf 3825410071) (lf 3825410071)) (node (lf 1466523) (lf 137998239203342) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 9076536757075279380502) (lf 2056413) (lf 2056413)) (lf 8658083905)) (node (node (lf 1026919682161262724) (lf 98966515908636) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 792724804284579878) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 9445777892120896274470) (lf 1990885) (lf 1990885)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 7046897703) (lf 95669054717996) (lf 7046897703) (lf 7046897703)) (node (lf 8412670172895966150788) (lf 882802294390292528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304034852) (lf 9445669811227397324848) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 7379562404179991855128) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 1153059507275825232) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114718443)) (node (node (lf 117110136316053) (lf 711652308504789016) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 1130512367248523272) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 8560181037701221892104) (lf 117112149942421) (lf 117112149942421)) (lf 13798732086116386258998)) (node (node (lf 1286173) (lf 900825483422752832) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1130512368053829652) (lf 12685058205) (lf 12685058205)) (node (lf 761885) (lf 8707655926492527198244) (lf 761885) (lf 761885)) (lf 3326211))) (node (node (node (lf 1409392645) (lf 3293521) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 117659421818926) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 1153059505128341552) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 7674737355146901635140) (lf 7047274535) (lf 7047274535))) (node (node (lf 774704907278172292) (lf 3408255) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477613) (lf 8264916051025648255006) (lf 4362477613) (lf 4362477613)) (node (lf 14027415751) (lf 1153055653616320539) (lf 14027415751) (lf 14027415751)) (lf 16040960209)) (node (node (lf 84023517546404981246148614) (lf 878296495806578716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220062870) (lf 1130484879725854732) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804116164807) (lf 738667308461096972) (lf 135804116164807) (lf 135804116164807)) (lf 17248985321)) (node (node (lf 999903581552459918) (lf 963882476215304259) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 1130500273559961622) (lf 12953575583) (lf 12953575583)) (node (lf 17114603743) (lf 8781587017975575740452) (lf 17114603743) (lf 17114603743)) (lf 3326229))) (node (node (node (lf 1543577607) (lf 3539291) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 123157516910646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 891820488761327684) (lf 7047094345) (lf 7047094345)) (node (lf 15503777959) (lf 9076861048134287851600) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222795) (lf 11543273516) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 8264961099116549947444) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 9002749773083725561864) (lf 1712209) (lf 1712209)) (lf 15638077617)) (node (node (lf 6715326495144419672198) (lf 963857187447791646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 417835) (lf 1130531059214909452) (lf 417835) (lf 417835)) (node (lf 6510256153) (lf 1044913185855307790) (lf 6510256153) (lf 6510256153)) (lf 70927023792239)) (node (node (lf 1400995) (lf 98966247473176) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151792) (lf 882795697320525860) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668572) (lf 1044926379994841126) (lf 140752589668572) (lf 140752589668572)) (lf 3309863))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 139651667968076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747592) (lf 1044943975603830854) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7315693613)) (node (node (lf 29139004465157) (lf 13690830915) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025196665124454420) (lf 1130480481410842632) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 9076590792574226530312) (lf 5839167571) (lf 5839167571)) (lf 9224480056519836713138)) (node (node (lf 204809) (lf 963864884029186092) (lf 204809) (lf 204809)) (node (lf 2056347) (lf 1130517865209397262) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 9076590800270807924758) (lf 2056415) (lf 2056415)) (lf 17249067233)) (node (node (lf 88859811120685952352403462) (lf 112160655638556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904130) (lf 882796796832153638) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 882802288551723056) (lf 1892547) (lf 1892547)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 7046832165) (lf 109962706092076) (lf 7046832165) (lf 7046832165)) (node (lf 12027736542807803314182) (lf 936845489918836784) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 9445804919216218685488) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 7896107267041817853976) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 1130537662458789992) (lf 130306155323589) (lf 130306155323589)) (lf 1958119)) (node (node (lf 117110136283269) (lf 819738699561877528) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 1130531058946473992) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 9076689871766028861448) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577880279)) (node (node (lf 121506572181645) (lf 963875884313002048) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 1130531059751780372) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 1044925280483213348) (lf 14832804045) (lf 14832804045)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 105565196386356) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 114359611818040) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 8707800059272789360708) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460911) (lf 8264961087021922041886) (lf 12953460911) (lf 12953460911)) (node (lf 14966988943) (lf 6051171642093026263048) (lf 14966988943) (lf 14966988943)) (lf 16040927409)) (node (node (lf 118207768879251) (lf 1144021518205829148) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 1130494775330652172) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 1152998479011184652) (lf 135804116066455) (lf 135804116066455)) (lf 16510779624)) (node (node (lf 6509813789) (lf 963886881576763476) (lf 6509813789) (lf 6509813789)) (node (lf 17114325175) (lf 1130517865746268182) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 9445777891021384646692) (lf 14967038111) (lf 14967038111)) (lf 3375389))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292621) (lf 116561118134336) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 1044942876092203076) (lf 128106595147973) (lf 128106595147973)) (lf 15638257865)) (node (node (lf 11745353871) (lf 12080144436) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579221) (lf 7896071254737473241142) (lf 31339638579221) (lf 31339638579221)) (node (lf 184724396580940) (lf 7231871349203642138632) (lf 184724396580940) (lf 184724396580940)) (lf 1153052362329948336)) (node (node (lf 7896026205551489900678) (lf 783720904101576748) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548459) (lf 1130537656284774412) (lf 1548459) (lf 1548459)) (node (lf 1549291054145536024) (lf 738671706507608084) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 14093884494345342271550)) (node (node (lf 6778363941) (lf 112160387203096) (lf 6778363941) (lf 6778363941)) (node (lf 140750441906352) (lf 1130517866685792292) (lf 140750441906352) (lf 140750441906352)) (node (lf 843877) (lf 1153012772662345766) (lf 843877) (lf 843877)) (lf 3506477))) (node (node (node (lf 9740205143286557491204) (lf 3244399) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060967) (lf 123159664394326) (lf 61026184060967) (lf 61026184060967)) (node (lf 12175328511995280900106) (lf 1130534361642156102) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 15906726061)) (node (node (lf 83418980840616371656237060) (lf 14362632278) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 846776247694688404) (lf 1130485978969063432) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14295916691) (lf 1044909887320424456) (lf 14295916691) (lf 14295916691)) (lf 7852433461)) (node (node (lf 84122707067016) (lf 878307492130979886) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575917) (lf 1130533258372415502) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 9445669796933746163734) (lf 1728667) (lf 1728667)) (lf 2105569)) (node (node (lf 1035927981531652258) (lf 139648446742556) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 1130517866820010022) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1071953475719856176) (lf 1925283) (lf 1925283)) (lf 3391803))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 90117) (lf 90117)) (node (lf 3825524773) (lf 105563719991326) (lf 3825524773) (lf 3825524773)) (node (lf 125907571875973) (lf 1071947981182058534) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 7674728336952530599984) (lf 7315726437) (lf 7315726437))) (node (node (lf 109960357789828) (lf 3482023) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049777679) (lf 7379400274593406222360) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 1130531063778312272) (lf 1663115) (lf 1663115)) (lf 1957999)) (node (node (lf 117108525670547) (lf 15033172035) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675319459988) (lf 792718755695558664) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1744981) (lf 8560172030501967134728) (lf 1744981) (lf 1744981)) (lf 16443547829)) (node (node (lf 10268868744) (lf 864790088998453300) (lf 10268868744) (lf 10268868744)) (node (lf 4094009373) (lf 1130494775867523092) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 8560036937906308562980) (lf 6510321741) (lf 6510321741)) (lf 3187075))) (node (node (node (lf 1597579) (lf 3293515) (lf 1597579) (lf 1597579)) (node (lf 7046897713) (lf 139649520484396) (lf 7046897713) (lf 7046897713)) (node (lf 13490512007) (lf 1130533260654116912) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 1062977062656868408) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 3416479) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 7084324429206577840156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 1130537662727225452) (lf 130305886822541) (lf 130305886822541)) (lf 17114718443)) (node (node (lf 1237015) (lf 954846689523949592) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1130537656016338952) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 8707908112678497615880) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577781975)) (node (node (lf 8117414155484147122316) (lf 1144019866924638272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1130537656821645332) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 7674728330355460833316) (lf 8523620447) (lf 8523620447)) (lf 3326221))) (node (node (node (lf 11074117765) (lf 3293529) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 123157382692916) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528713) (lf 138004547862584) (lf 4899528713) (lf 4899528713)) (node (lf 15638257863) (lf 9445669823322025230406) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879698046982) (lf 10940022812) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3557187603) (lf 9371954882630858309662) (lf 3557187603) (lf 3557187603)) (node (lf 16040648847) (lf 7231799291609604079624) (lf 16040648847) (lf 16040648847)) (lf 15906709713)) (node (node (lf 118207768879239) (lf 819741998096760862) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 882790748511567884) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553853078) (lf 738668407972724750) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056427)) (node (node (lf 6509797401) (lf 1144031961552699459) (lf 6509797401) (lf 6509797401)) (node (lf 1581121) (lf 747687708499165220) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 7305703377987562766374) (lf 794719) (lf 794719)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 116561655005256) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035269) (lf 1130534361507938372) (lf 128107132035269) (lf 128107132035269)) (lf 7449976939)) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 8265096213702441074752) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 9445480638052814864392) (lf 15101206729) (lf 15101206729)) (lf 13651122103080490516530)) (node (node (lf 204823) (lf 864785690951942188) (lf 204823) (lf 204823)) (node (lf 1564827) (lf 1130494775464869902) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 9076861015148939018260) (lf 1827037) (lf 1827037)) (lf 9408965512754617893054)) (node (node (lf 810742502000967812) (lf 86871887822876) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 1130537657895387172) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 8560226090190170095654) (lf 942187) (lf 942187)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 117658348077086) (lf 3288653833) (lf 3288653833)) (node (lf 7822338331541218279556) (lf 1153059504457252902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 9445624775231123537968) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 7379508360984463310872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 1130537660848177232) (lf 59928820162573) (lf 59928820162573)) (lf 13503584176538450182190)) (node (node (lf 117108525703317) (lf 17047249022) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508531) (lf 882790748243132424) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135043605) (lf 9076680864566774104072) (lf 64327135043605) (lf 64327135043605)) (lf 69826975260759)) (node (node (lf 1302683) (lf 900819985864613942) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 85222083723284) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 7305703376888051138596) (lf 761941) (lf 761941)) (lf 3260675))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 109962840309806) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 1130537658700693552) (lf 14430036103) (lf 14430036103)) (node (lf 7449944167) (lf 1153051255569743928) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719405) (lf 8265042150715703230492) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 1153059509154873452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114718383)) (node (node (lf 47832447049751) (lf 1143997876692082712) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220161190) (lf 1153059502443986952) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7986667543) (lf 9445795890026731372552) (lf 7986667543) (lf 7986667543)) (lf 17249001717)) (node (node (lf 855771350710796430) (lf 1144024264971190339) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 747682760361295894) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 9445624768634053771300) (lf 8523603999) (lf 8523603999)) (lf 3424531))) (node (node (node (lf 13221798021) (lf 3440987) (lf 13221798021) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 112162400469046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028805) (lf 138005219033144) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 9445831952908610863174) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879698046982) (lf 10603749406) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 7822338316140471222316) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159822) (lf 738665109437841416) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 15906513073)) (node (node (lf 100615985488007) (lf 918821190502998046) (lf 100615985488007) (lf 100615985488007)) (node (lf 499739) (lf 936833944040112140) (lf 499739) (lf 499739)) (node (lf 6510272585) (lf 792711603501269006) (lf 6510272585) (lf 6510272585)) (lf 1711438234393477180)) (node (node (lf 319523) (lf 86871619387416) (lf 319523) (lf 319523)) (node (lf 8657575985) (lf 90163711868955) (lf 8657575985) (lf 8657575985)) (node (lf 8657838161) (lf 9445525690541763067942) (lf 8657838161) (lf 8657838161)) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 116561923440716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249747652) (lf 1153029267149291588) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1941613)) (node (node (lf 29139004465171) (lf 13423370312) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 7896161336625625464904) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 8707655911099364409352) (lf 15101206733) (lf 15101206733)) (lf 16577880275)) (node (node (lf 204821) (lf 918828892922937388) (lf 204821) (lf 204821)) (node (lf 2056371) (lf 882790748645785614) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 6494001593950499291158) (lf 1810587) (lf 1810587)) (lf 70927023611969)) (node (node (lf 8412526040113556504708) (lf 100066027552796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1130500274633703462) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 9076861025044543668262) (lf 1876163) (lf 1876163)) (lf 3506485)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 7046750217) (lf 98967589650476) (lf 7046750217) (lf 7046750217)) (node (lf 1630279) (lf 1130511270421233712) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 9076843016143592292400) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3277175) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 7822284261949826400280) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939107644646129676) (lf 1062977065811017832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958123)) (node (node (lf 99516339626117) (lf 878288798956634136) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 936833943771676680) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 8707754990291166740488) (lf 134705007206597) (lf 134705007206597)) (lf 13798700558169410289718)) (node (node (lf 1946329101) (lf 900827140743299136) (lf 1946329101) (lf 1946329101)) (node (lf 12684992669) (lf 936833944576983060) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 9002803831672416895012) (lf 15101305045) (lf 15101305045)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 107762541953080) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 8560181070686570725444) (lf 7986864231) (lf 7986864231))) (node (node (lf 918820095354028164) (lf 3441023) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1369129474381430828) (lf 8264925058224903012382) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14027415695) (lf 6124949611188743929864) (lf 14027415695) (lf 14027415695)) (lf 16040960177)) (node (node (lf 84023517546408279848181766) (lf 783715955829489692) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 738675560435449868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 7674584201973245181964) (lf 118211661586583) (lf 118211661586583)) (lf 140753999134952)) (node (node (lf 8191210140077751713934) (lf 1008918479804039244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 85222217941014) (lf 17114341567) (lf 17114341567)) (node (lf 15101321375) (lf 9002947946860493013028) (lf 15101321375) (lf 15101321375)) (lf 3162391))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 139650191573046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416009) (lf 1130512371275055172) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 9445795929609149972560) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 13087637548) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 8265006135112823734324) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 9445471630853560107016) (lf 53331750395977) (lf 53331750395977)) (lf 17248690353)) (node (node (lf 7895918115861830975622) (lf 1008895937332641822) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11584834534455200006170) (lf 1062934733606715404) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510157849) (lf 1152999578522812430) (lf 6510157849) (lf 6510157849)) (lf 14093889002893308969022)) (node (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 891802896575283236) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564942032) (lf 1062940778772758566) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375405))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 117661971955796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249731208) (lf 1130531063107223622) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7315497005)) (node (node (lf 46732801187861) (lf 13691805772) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 698136016694919176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839151123) (lf 9445525674049088651272) (lf 5839151123) (lf 5839151123)) (lf 2007157)) (node (node (lf 466969) (lf 1144008871808360492) (lf 466969) (lf 466969)) (node (lf 9224227824150015983770) (lf 1044920335231418382) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 1153003976569323542) (lf 1826971) (lf 1826971)) (lf 17249067201)) (node (node (lf 100617059360903) (lf 116558702215196) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926090784102505085681668) (lf 1130511269750145062) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 891809487940681776) (lf 1892515) (lf 1892515)) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 3825508361) (lf 112161729380396) (lf 3825508361) (lf 3825508361)) (node (lf 98531217821732469624815622) (lf 1130517867491098672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 936856480001851448) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957888517) (lf 3187075) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384938639) (lf 8265042148516679974936) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 1130538761970434152) (lf 114912724033677) (lf 114912724033677)) (lf 16040911023)) (node (node (lf 6641530511650192507012) (lf 864780748853870616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 1062934733338279944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 9445624753240890982408) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577880247)) (node (node (lf 846763051944411276) (lf 963875879145463872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 1062934734143586324) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 1071946878650089508) (lf 14832803997) (lf 14832803997)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 109963242962996) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416071) (lf 138002668585016) (lf 5436416071) (lf 5436416071)) (node (lf 7986798631) (lf 9445669822222513602628) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828892453707908) (lf 10200834072) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953460909) (lf 9371810767442782191646) (lf 12953460909) (lf 12953460909)) (node (lf 16040730767) (lf 6124958618387998687240) (lf 16040730767) (lf 16040730767)) (lf 17248936145)) (node (node (lf 87421443301511) (lf 774706001822973982) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543159) (lf 792718755963994124) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553951430) (lf 9445624755439914237964) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17181884648)) (node (node (lf 4362330137) (lf 1008922877850550356) (lf 4362330137) (lf 4362330137)) (node (lf 12819226783) (lf 1130531059885998102) (lf 12819226783) (lf 12819226783)) (node (lf 2089183) (lf 9076861023945032040484) (lf 2089183) (lf 2089183)) (lf 3440925))) (node (node (node (lf 4764852231) (lf 3228003) (lf 4764852231) (lf 4764852231)) (node (lf 95119232770189) (lf 117660629778496) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 1130531062973005892) (lf 110514274869385) (lf 110514274869385)) (lf 15638257865)) (node (node (lf 783713206178758790) (lf 13087703092) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864371) (lf 8265006136212335362102) (lf 64325255864371) (lf 64325255864371)) (node (lf 184724396580936) (lf 7674593206973476683784) (lf 184724396580936) (lf 184724396580936)) (lf 1153052362061512880)) (node (node (lf 7896026205551422750854) (lf 878297596391964716) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548443) (lf 1153059502712422412) (lf 1548443) (lf 1548443)) (node (lf 1549291054011318296) (lf 7674584206371291693076) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 9445881521099734106334)) (node (node (lf 55528894341157) (lf 116558433779736) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 1044925283906158628) (lf 565315) (lf 565315)) (node (lf 942181) (lf 7305793449980110340134) (lf 942181) (lf 942181)) (lf 3359023))) (node (node (node (lf 110511187370119) (lf 3260783) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026184060943) (lf 139652339056726) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679563) (lf 1130537660177088582) (lf 1679563) (lf 1679563)) (lf 15906676941)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098981675319574692) (lf 738675560167014408) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16309215443) (lf 1062924286098341896) (lf 16309215443) (lf 16309215443)) (lf 13724904574675183108148)) (node (node (lf 84122707067016) (lf 1008901984982138926) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575901) (lf 1071941932995690510) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 9076861016248450646038) (lf 2056395) (lf 2056395)) (lf 2105537)) (node (node (lf 1035923583015338118) (lf 94568603549726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747322053) (lf 1044926383417786406) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1098975073886732336) (lf 1990851) (lf 1990851)) (lf 3440955))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 2617548809) (lf 109961766567966) (lf 2617548809) (lf 2617548809)) (node (lf 125908377247941) (lf 1130534359494672422) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 9445615768031868780592) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803497552822404) (lf 3539315) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91276186993368266130636814) (lf 6641539518842936737816) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 1062963871671484496) (lf 1679437) (lf 1679437)) (lf 69826438324271)) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 1130500272620437512) (lf 1499191) (lf 1499191)) (node (lf 7852433477) (lf 8707745983091911983112) (lf 7852433477) (lf 7852433477)) (lf 16443416757)) (node (node (lf 237595) (lf 963869282075697204) (lf 237595) (lf 237595)) (node (lf 499757) (lf 792714901499109396) (lf 499757) (lf 499757)) (node (lf 794717) (lf 9002758795676143108132) (lf 794717) (lf 794717)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 7046832137) (lf 98967723868206) (lf 7046832137) (lf 7046832137)) (node (lf 127008023060679) (lf 1071953478740197424) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 1071984262045827128) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093899) (lf 3441021) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715618958) (lf 7527046286976412385308) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 1108015258624950299) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040943791)) (node (node (lf 17044108140563) (lf 954870333587488792) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015642742935) (lf 1107970729612066824) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 8781695088973470040072) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 1153059503249293332) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 9445615761434799013924) (lf 6510338079) (lf 6510338079)) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3342681) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350157) (lf 139650057355316) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259986953) (lf 130852286480440) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 9076861042636729712710) (lf 15638257831) (lf 15638257831))) (node (node (lf 1215988393071165446) (lf 10469531676) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 7717953587) (lf 7379508371979579588652) (lf 7717953587) (lf 7717953587)) (node (lf 1071978771065159878) (lf 7305586267904576503816) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 15906709681)) (node (node (lf 118209782161559) (lf 864780749256523806) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 1130511268005314572) (lf 3825639449) (lf 3825639449)) (node (lf 6510272597) (lf 7674584203072756809742) (lf 6510272597) (lf 6510272597)) (lf 8658002029)) (node (node (lf 6510092317) (lf 1144037461594194016) (lf 6510092317) (lf 6510092317)) (node (lf 4362543153) (lf 1130494776941264932) (lf 4362543153) (lf 4362543153)) (node (lf 8657838161) (lf 8560081975002093977638) (lf 8657838161) (lf 8657838161)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3228009) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 117661166649416) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455598217) (lf 1130537660042870852) (lf 114912455598217) (lf 114912455598217)) (lf 16040960235)) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 7822338331533634011208) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712329) (lf 792708304966385672) (lf 1712329) (lf 1712329)) (lf 16577896691)) (node (node (lf 31337759301641) (lf 878307491996762156) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 792718756098211854) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 738672806019235862) (lf 1810643) (lf 1810643)) (lf 2105473)) (node (node (lf 1026919682631049378) (lf 94568469331996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 1153011674963247140) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 9445669805729839185958) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 7046832167) (lf 123155906297886) (lf 7046832167) (lf 7046832167)) (node (lf 8412634141899923931268) (lf 96767425577008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 8560226095687728234544) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3342709) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 7822230218754297856024) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551661581) (lf 1130538760359821392) (lf 59928551661581) (lf 59928551661581)) (lf 1648378493627318318)) (node (node (lf 99516071190661) (lf 878287699444989976) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 1130511267736879112) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 9445615746041636225032) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 69826975162455)) (node (node (lf 1269907) (lf 1008906383028650038) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 137998641856532) (lf 12953559197) (lf 12953559197)) (node (lf 761933) (lf 7674638258362913259556) (lf 761933) (lf 761933)) (lf 3285391))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 112161863598126) (lf 11745468587) (lf 11745468587)) (node (lf 15503777927) (lf 1130538758212337712) (lf 15503777927) (lf 15503777927)) (node (lf 7986815079) (lf 1153052355081388088) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835717) (lf 3359103) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 7822338307344378200092) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 1130537662861443182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040960233)) (node (node (lf 84022336846697872777953286) (lf 1144021517937393688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161174) (lf 1130481581190922252) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 65426780905495) (lf 9445804897225986129928) (lf 65426780905495) (lf 65426780905495)) (lf 16577896681)) (node (node (lf 999886538786652302) (lf 1144024269602144328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 1130494776001740822) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 8560226089090658467876) (lf 15101321431) (lf 15101321431)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3473755) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 116560447045686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899512329) (lf 140747891277880) (lf 4899512329) (lf 4899512329)) (node (lf 16577781959) (lf 8707908152260916215888) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911371) (lf 13087522846) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 7822239241346715402292) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065127054) (lf 7674584199774221926408) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 17248886993)) (node (node (lf 118208171532423) (lf 954849988058832926) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 1130517865075179532) (lf 516147) (lf 516147)) (node (lf 6510272537) (lf 8560081961807954444302) (lf 6510272537) (lf 6510272537)) (lf 1711431637323710524)) (node (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241712) (lf 90170355810340) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564942032) (lf 882796790993584166) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 117661435084876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936859236700815496) (lf 1153059506470518852) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315742797)) (node (node (lf 29139004497941) (lf 13690830883) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 8265096220299510841420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206729) (lf 8781442887394336833544) (lf 15101206729) (lf 15101206729)) (lf 16577880243)) (node (node (lf 1677893641) (lf 918841537910636588) (lf 1677893641) (lf 1677893641)) (node (lf 1400987) (lf 1130511268139532302) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 9445480645749396258838) (lf 1827027) (lf 1827027)) (lf 8657838145)) (node (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 91269867438118) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 9445795906519405789222) (lf 1876131) (lf 1876131)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 3825606693) (lf 100067101294636) (lf 3825606693) (lf 3825606693)) (node (lf 12027736550504451858498) (lf 891809493645049904) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443580645) (lf 9445777897618454413360) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3309943) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 7896071238244798824472) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 1130533264412213352) (lf 130305886871749) (lf 130305886871749)) (lf 16040943791)) (node (node (lf 117108525670533) (lf 878300893584719896) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 1130517864806744072) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 8781541966586139164680) (lf 121510330671253) (lf 121510330671253)) (lf 13798732086115580952630)) (node (node (lf 85837127663780156267462668) (lf 918839882200670272) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864795044384964764) (lf 1130517865612050452) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101305037) (lf 9445525689442251440164) (lf 15101305037) (lf 15101305037)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 3375445) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 139649654702126) (lf 15772016811) (lf 15772016811)) (node (lf 4899528773) (lf 138001863180344) (lf 4899528773) (lf 4899528773)) (node (lf 7449927751) (lf 9445624786226239815748) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828891447050372) (lf 3473791) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751783085) (lf 7822239229252087496734) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730823) (lf 630578718380752904) (lf 16040730823) (lf 16040730823)) (lf 17248936169)) (node (node (lf 87421443301523) (lf 878297595318222876) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 1130493675819008012) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 9445471633052583362572) (lf 135804653068487) (lf 135804653068487)) (lf 140753999134952)) (node (node (lf 2080612377) (lf 1144026463994478659) (lf 2080612377) (lf 2080612377)) (node (lf 12819292335) (lf 137998776074262) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 9076734923155465437220) (lf 1827031) (lf 1827031)) (lf 3277079))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307602444) (lf 109964048269376) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028745) (lf 936856485035114564) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 9076861061328427384936) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480967) (lf 11678277678) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 7822320306140008218676) (lf 1482805) (lf 1482805)) (node (lf 1513262256791060552) (lf 6494001586253917896712) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1153052362330144976)) (node (node (lf 7896026205551489900690) (lf 1008913529518686238) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564861) (lf 1130533258238197772) (lf 1564861) (lf 1564861)) (node (lf 1549291054145634376) (lf 9076861011850404134926) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 14093889002893308837950)) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 1130512369127571492) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668560) (lf 1071947978161717286) (lf 140752589668560) (lf 140752589668560)) (lf 3391789))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 1062958374113345606) (lf 1663051) (lf 1663051)) (lf 13429720636300764741676)) (node (node (lf 83418980840616371656237074) (lf 14227767363) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 134702322573477) (lf 1130484879457419272) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 882780298319167496) (lf 14430150867) (lf 14430150867)) (lf 7852679253)) (node (node (lf 3825410057) (lf 1144021519279570988) (lf 3825410057) (lf 3825410057)) (node (lf 1548349) (lf 1130531059349127182) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 9445615753738217619478) (lf 1728715) (lf 1728715)) (lf 17249067233)) (node (node (lf 127005875364007) (lf 117658213859356) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 1130512369261789222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1044931877552980016) (lf 1990891) (lf 1990891)) (lf 3506487)))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 1597575) (lf 1597575)) (node (lf 7046897701) (lf 116559775957036) (lf 7046897701) (lf 7046897701)) (node (lf 12027736550504384708614) (lf 1044931880975925296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 1153029265336860728) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 6346391615862070296604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 1153059508886437992) (lf 130306155323533) (lf 130306155323533)) (lf 2089199)) (node (node (lf 7822122132367603810436) (lf 864774695835664408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104703966975552176150) (lf 1130533257969762312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653364884) (lf 8560226073697495678984) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17114783975)) (node (node (lf 990878240020267148) (lf 963877535526600768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 1130533258775068692) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 1107975676205924388) (lf 14832738461) (lf 14832738461)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3178841) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 112162266251316) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874311) (lf 127553751547960) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 9076861041537218084932) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 10939990040) (lf 1171471) (lf 1171471)) (node (lf 105564995961004) (lf 7822320294045380313118) (lf 105564995961004) (lf 105564995961004)) (node (lf 13624729743) (lf 6493893499862860808200) (lf 13624729743) (lf 13624729743)) (lf 17248936113)) (node (node (lf 100615985504407) (lf 878296495940796446) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 1130500272888872972) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 9445669791436188024844) (lf 999917328870719638) (lf 999917328870719638)) (lf 17181868264)) (node (node (lf 6509813785) (lf 1144030862041055299) (lf 6509813785) (lf 6509813785)) (node (lf 17114325167) (lf 1062934734277804054) (lf 17114325167) (lf 17114325167)) (node (lf 1826975) (lf 9445795905419894161444) (lf 1826975) (lf 1826975)) (lf 3473693))) (node (node (node (lf 4764917767) (lf 3309923) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511141) (lf 123158187999296) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035271) (lf 1062957274601717828) (lf 128107132035271) (lf 128107132035271)) (lf 1908965)) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 7896107283534492270646) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 8560036922513145774088) (lf 14027432137) (lf 14027432137)) (lf 1153051262549885104)) (node (node (lf 1253401) (lf 810742501865848876) (lf 1253401) (lf 1253401)) (node (lf 2056381) (lf 1130485979371716622) (lf 2056381) (lf 2056381)) (node (lf 761883) (lf 9445471637450629873684) (lf 761883) (lf 761883)) (lf 9445881521099734106302)) (node (node (lf 88255274414894044026257412) (lf 117657945423896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 1130531060825522212) (lf 581699) (lf 581699)) (node (lf 827459) (lf 8560172046994641551398) (lf 827459) (lf 827459)) (lf 3408175))) (node (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (node (lf 25841409253391) (lf 139653010145376) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 1130538759688732742) (lf 15772262603) (lf 15772262603)) (lf 15906676909)) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319574676) (lf 1130493675550572552) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14430134419) (lf 1152996279987929096) (lf 14430134419) (lf 14430134419)) (lf 16443662549)) (node (node (lf 10268885140) (lf 1144021519413788718) (lf 10268885140) (lf 10268885140)) (node (lf 532541) (lf 1130534357884059662) (lf 532541) (lf 532541)) (node (lf 1663131) (lf 6494001601647080685604) (lf 1663131) (lf 1663131)) (lf 17248821441)) (node (node (lf 1035927981061849222) (lf 95668115193886) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 1130531060959739942) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 1107982273275691056) (lf 1990819) (lf 1990819)) (lf 3473723))))) (node (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 7046750245) (lf 112160789856286) (lf 7046750245) (lf 7046750245)) (node (lf 117111747289221) (lf 1130537658029604902) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 7674737344151785357360) (lf 7047258181) (lf 7047258181))) (node (node (lf 109961364447366) (lf 3195253) (lf 109961364447366) (lf 109961364447366)) (node (lf 91277957943850287122169894) (lf 7379409281792660979736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162629) (lf 1130533262801600592) (lf 59928820162629) (lf 59928820162629)) (lf 69826438291503)) (node (node (lf 86321931657349) (lf 17046986878) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796967) (lf 85221278416904) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704818709) (lf 8781532959386884407304) (lf 5704818709) (lf 5704818709)) (lf 1103514964915290292)) (node (node (lf 253979) (lf 1144013269854871604) (lf 253979) (lf 253979)) (node (lf 499741) (lf 792718756500865044) (lf 499741) (lf 499741)) (node (lf 6510321693) (lf 9445480653445977653284) (lf 6510321693) (lf 6510321693)) (lf 3219847))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 7046897673) (lf 100067235512366) (lf 7046897673) (lf 7046897673)) (node (lf 118210990497927) (lf 1130534360165761072) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 1153049056546455608) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 7822230220953321111580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 1108015261108060268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718439)) (node (node (lf 30238650343447) (lf 963853888912908312) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 1130538755527983112) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667591) (lf 9445777875628221857800) (lf 7986667591) (lf 7986667591)) (lf 16577650871)) (node (node (lf 2080563215) (lf 918844286085726280) (lf 2080563215) (lf 2080563215)) (node (lf 4228243487) (lf 738675561106538518) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 7674737337554715590692) (lf 8523604055) (lf 8523604055)) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 105565330604086) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416069) (lf 138004682096696) (lf 5436416069) (lf 5436416069)) (node (lf 16577847527) (lf 9445795924111591833670) (lf 16577847527) (lf 16577847527))) (node (node (lf 1215997189164187654) (lf 13087506460) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 7717969971) (lf 7527082324569524437036) (lf 7717969971) (lf 7717969971)) (node (lf 999913480043151502) (lf 6125057697579801018376) (lf 999913480043151502) (lf 999913480043151502)) (lf 17248919761)) (node (node (lf 100615985488019) (lf 864777994370547742) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543129) (lf 891797947766325260) (lf 4362543129) (lf 4362543129)) (node (lf 5839167561) (lf 8560027918612425900046) (lf 5839167561) (lf 5839167561)) (lf 1711438234930479164)) (node (node (lf 6510092313) (lf 1144037463741677664) (lf 6510092313) (lf 6510092313)) (node (lf 70922862534705) (lf 792723704772952100) (lf 70922862534705) (lf 70922862534705)) (node (lf 794705) (lf 9002803832771928522790) (lf 794705) (lf 794705)) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 1130538759554515012) (lf 128106595131529) (lf 128106595131529)) (lf 16040943787)) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 8265060189303468556360) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843409) (lf 7305703361494888349704) (lf 1843409) (lf 1843409)) (lf 16443662547)) (node (node (lf 1677910025) (lf 900827139401121836) (lf 1677910025) (lf 1677910025)) (node (lf 1466539) (lf 85221681070094) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 7674584207470803320854) (lf 1810635) (lf 1810635)) (lf 8658083937)) (node (node (lf 1026915284114751620) (lf 95667980976156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 1153059504323035172) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 8707908129171172032550) (lf 1892581) (lf 1892581)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 3825524745) (lf 139648580960286) (lf 3825524745) (lf 3825524745)) (node (lf 8412670170696942895236) (lf 138000520904752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 8707800048277673082928) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3211639) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 7896026202248525037592) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 1153035864219058256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1648386740300070958)) (node (node (lf 117108257235077) (lf 734173610880778264) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508519) (lf 891797947497889800) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 7674737322161552801800) (lf 134704470319301) (lf 134704470319301)) (lf 69826975031351)) (node (node (lf 1269899) (lf 1008913531129298998) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 891797948303196180) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 8560081973902582349860) (lf 6241755165) (lf 6241755165)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 116559910174766) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 1153018272033013808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1153055653616320568) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477615) (lf 7084324430306089467934) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898083468) (lf 1130538762775740532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17248936173)) (node (node (lf 84023517438318590189256710) (lf 878288799225069596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107986125593821334) (lf 698139315498287116) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103367511432038389123694614) (lf 9445831918823750402056) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249001705)) (node (node (lf 999903581552459926) (lf 954875276826345539) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 792718756635082774) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 8707800041680603316260) (lf 1843423) (lf 1843423)) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1006706695) (lf 1006706695)) (node (lf 90673421184014633310388236) (lf 117659958689846) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259970569) (lf 140754333728824) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 9445777915210640457808) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480971) (lf 11544059948) (lf 10671480971) (lf 10671480971)) (node (lf 12282388627) (lf 7896026217641687826484) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 8560027915313891016712) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17248886961)) (node (node (lf 118209782210711) (lf 963859941058854942) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 1044920335097200652) (lf 516139) (lf 516139)) (node (lf 6510256201) (lf 9445525677347623534606) (lf 6510256201) (lf 6510256201)) (lf 2089087)) (node (node (lf 1368227) (lf 95667712540696) (lf 1368227) (lf 1368227)) (node (lf 106115624304816) (lf 137999715598372) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709958095056) (lf 936839987327336486) (lf 123709958095056) (lf 123709958095056)) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3260781) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 123158993305676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044945627757707400) (lf 1130517868967493702) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7315742765)) (node (node (lf 46732801155093) (lf 13691543628) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 698134917183275016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 9002803816279254106120) (lf 1728595) (lf 1728595)) (lf 16309182643)) (node (node (lf 3825410069) (lf 954857684640227372) (lf 3825410069) (lf 3825410069)) (node (lf 2056363) (lf 1130512367651176462) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 792716001547780118) (lf 1827019) (lf 1827019)) (lf 2105599)) (node (node (lf 3691372583) (lf 109961632350236) (lf 3691372583) (lf 3691372583)) (node (lf 55531042086981) (lf 137999849816102) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 9445804913718660546598) (lf 1925351) (lf 1925351)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 3288637449) (lf 105564659515436) (lf 3288637449) (lf 3288637449)) (node (lf 12027664485213765386246) (lf 1130512369932877872) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241477) (lf 9076861030542101807152) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3342711) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 7822320290746845429784) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 1130534363923857512) (lf 112713566560397) (lf 112713566560397)) (lf 17114718439)) (node (node (lf 117110136348821) (lf 819744752580083736) (lf 117110136348821) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 1044920334828765192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 9002902895471056437256) (lf 134704470204565) (lf 134704470204565)) (lf 17114783987)) (node (node (lf 103914386137229) (lf 954868679756505152) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 1044920335634071572) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 936838887815708708) (lf 15101304989) (lf 15101304989)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 100067638165556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 138001997414456) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 8560226106682844512324) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828892453707914) (lf 3506559) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879702701) (lf 7896026205547059920926) (lf 11879702701) (lf 11879702701)) (node (lf 14027382927) (lf 9445363544462503018504) (lf 14027382927) (lf 14027382927)) (lf 16040927441)) (node (node (lf 100615582834835) (lf 954870333855924252) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 747682759690207244) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 7674638245168773726220) (lf 122609976533143) (lf 122609976533143)) (lf 17181884660)) (node (node (lf 4362330141) (lf 963886874261880899) (lf 4362330141) (lf 4362330141)) (node (lf 12819292319) (lf 1130511268676403222) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 9445669804630327558180) (lf 17114587351) (lf 17114587351)) (lf 3326231))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1543626759) (lf 1543626759)) (node (lf 97318390292645) (lf 112163071557696) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 1130517868833275972) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908967) (lf 9076870070726705397868) (lf 1908967) (lf 1908967))) (node (node (lf 11745222791) (lf 12080930868) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 8265042163909842763828) (lf 31339638579237) (lf 31339638579237)) (node (lf 184723389907016) (lf 747672308692598792) (lf 184723389907016) (lf 184723389907016)) (lf 1071986469257216176)) (node (node (lf 7896026202252887867526) (lf 1144001175226966046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 1071941932861472780) (lf 1548467) (lf 1548467)) (node (lf 1549285556453179416) (lf 9445804900524521013262) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 14093889002892771967038)) (node (node (lf 3557138469) (lf 109961363914776) (lf 3557138469) (lf 3557138469)) (node (lf 140750441922736) (lf 936838892849070116) (lf 140750441922736) (lf 140750441922736)) (node (lf 140752589652176) (lf 1098969576328593446) (lf 140752589652176) (lf 140752589652176)) (lf 3457325))) (node (node (node (lf 4899151881) (lf 3211631) (lf 4899151881) (lf 4899151881)) (node (lf 26941189316623) (lf 139652204838996) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181279307) (lf 1130533262130511942) (lf 7181279307) (lf 7181279307)) (lf 15906726093)) (node (node (lf 83418980840614172431630340) (lf 14228676692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 698140414741495816) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 936823494652919816) (lf 16309199059) (lf 16309199059)) (lf 7852564565)) (node (node (lf 84122774184073) (lf 864786796906020910) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 1062934733740933134) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 9445624760937472376854) (lf 2056403) (lf 2056403)) (lf 17249067201)) (node (node (lf 819750800901554310) (lf 123155772080156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115941660810297348) (lf 936839992360697894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1062946276330897456) (lf 1925315) (lf 1925315)) (lf 3359035)))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 7046733833) (lf 117659287601196) (lf 7046733833) (lf 7046733833)) (node (lf 14430052551) (lf 1130531061630828592) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 1153030364848504888) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797112474035109892) (lf 3375485) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8781505959783715651750) (lf 6715326497336932417564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 1130534364192292972) (lf 130306960629957) (lf 130306960629957)) (lf 17114718383)) (node (node (lf 7822230218758660702340) (lf 878307490654584856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 1071941932593037320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 8707800026287440527368) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114783959)) (node (node (lf 990895282651873428) (lf 1008911880586788928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523358271) (lf 1071941933398343700) (lf 8523358271) (lf 8523358271)) (node (lf 1008927826794610844) (lf 1153011673150717988) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3211609) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 116560312827956) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453641) (lf 138004279394360) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 8560226107782356140102) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750411) (lf 10201096216) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 8265096195010743402526) (lf 1466419) (lf 1466419)) (node (lf 16040845511) (lf 639585917635510280) (lf 16040845511) (lf 16040845511)) (lf 16040730801)) (node (node (lf 118208171548823) (lf 878297595452440606) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 85221546852364) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553951382) (lf 9076861010750892507148) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089211)) (node (node (lf 6510092319) (lf 1008923975214694486) (lf 6510092319) (lf 6510092319)) (node (lf 17114325151) (lf 1130534358420930582) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 9445831934216913190948) (lf 17114587295) (lf 17114587295)) (lf 3490077))) (node (node (node (lf 4765048839) (lf 3424613) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 139650862661696) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 1130533261996294212) (lf 114912455614601) (lf 114912455614601)) (lf 15638241481)) (node (node (lf 82814444134824463330082835) (lf 12214362166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 7822320312737077985344) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206733) (lf 8707610875103090622472) (lf 15101206733) (lf 15101206733)) (lf 1990771)) (node (node (lf 31337759301653) (lf 810742495423397932) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 738675560569667598) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 1153002877057695764) (lf 778267) (lf 778267)) (lf 9445881521099733975230)) (node (node (lf 99517413499013) (lf 123155503644696) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 1062939682415673380) (lf 614467) (lf 614467)) (node (lf 876647) (lf 9445615762534310641702) (lf 876647) (lf 876647)) (lf 3440943))) (node (node (node (lf 83572078723204) (lf 3309935) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026049810471) (lf 6641530511643681980440) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 1153059506604736582) (lf 13758980235) (lf 13758980235)) (lf 15906480301)) (node (node (lf 117108257235091) (lf 15033172003) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 747682759421771784) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16309182611) (lf 7305793433487435923464) (lf 16309182611) (lf 16309182611)) (lf 16443662517)) (node (node (lf 84122707067016) (lf 819754099167117364) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094074925) (lf 738675560972320788) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 747687701855387684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17248821441)) (node (node (lf 8486322024707295297670) (lf 98966650126366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 1062940781927301158) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 1153018270220484656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p26567 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc140fe4f1180aa3e1a147cdad1e220a3a7c8c1670c723e42788cd9704421b146c6488b913a21642f2468b90a6225232fc1cf03f90a3e1478f968833222c409428f88320a3c6d78d970c86073c0fd82751b6a08840ba8d8d1f0a0a446d88d45009e1a2c6d184590cbd1a2e3198663005e01e43cd879d113a200440688811e0e36cc3988db70ea21a2a32fcdb11b6a190c1f2842f0b6a1b3c7738db70ea229a2147c64307ca2f646cb820f044236046c681cf03fa07ec7c287270e360a3c217865f1e2217fa38acf070e2a01e220ccda7083219147cbcd811f2b083c6cb44199b2e01541ee820f044205d46c08d8d039e07ec7c28275052236c46a286350832205c40d889b11221e643d380790006031a7c8c05507ba14a420d8817103a226c43e87990f6a3e427c9c8191e313e4603c800502613c162818f049f1f14e46b34f058a0a14246d18f051ab53e3611a83729e23120433447159e222032388c7150bc21c427c5c02f1e0d3e260d38d449f0f0f7431c852708353e161498ed89f07363414981fa84c70efc2df83d684b3098c12c83729f033a9c40c4f7f903e195442988669efb3bf44304f0787b6183428283f68a870f9422d8f068a8315042b685429ef701cc22d8f769ef313d429f4f77807e020a7bac50707ed3dc61988f710261215e1f188569ee70f7420d812f1ee30c0c40e43318c7214b420d432f865e0d7c1984f6f80723ce27b6c057034e04ba7b5c8910f4d3da6008800d02a10c0e43e87b485ff0c0c1ab82fe9ecf16d420f853a9ecb164c2d685ce9d4b01cc7524f63827e16e429f4f618216166c28e4f5f89ce16bc2e94f5d8b761a743ad4eaf877a3aba0acc03900fe005c05a415582b200640aa4edd8e423b727adc1cd0086078a7acc47b098d3d5e070811a89db13b43bc85d49eab007c0528e749ea709447a8c8a70faf220c3eb4f4f899a131404a80da9e9b08ac14541eb8c4a07aa7a5c5110afd3d2604680b08baf175c7784f47819e00a20ffc3b7077607fa7a2c3b506513d0e07081529e8315c42634e6b9cd60a2a776c18b1dda06ba79fc11705f93cf604680da9e7716d42bf4f39811a02d2072c18b01ca15fa795c1031e553cde32781fe9e6b158c2b384c48baf0f8c2c98595082106be2de81ae8bab175c2b185d49e6722e43ffc35310121ffa798c31b1e5f22cc3f8c8990fe13cb61f186210822166c28b8e5c9e57166c72e4eb187763ac20d0c18903413ca604680b29e4f063c0c480b29e4b2064443c89d110d3c8e0e8822f00513c864e589c90372277a78fc27714513c761d783ce9e37006c2ff4f198c7a3c5e1ee84189e2b012428e488990fa22223e8c1cf0c9617fa3c7c7d10f1e207c20e4f138c9601940fd4f11913a1e6a3f1c8910fc520c642988309e1f3bf44154f0d902e226c3cc4ba398920b8c5d14f0b80c2131a784c8a5106f226441b4f07807e103a375c5ff0e821bac2bf4f058092103a781c39b07993c061be874687eb0f6c1fa4eff87ba105277ec89b102d3bee2b5857d094d3be60358ef780e6131a373c7410dcd3bd61ed860708920fd2779c47b094d3bc62d785ce8dcf1b9c2bf4eef845a024c06d4eed81c2047205dc5bf077e1d8205bc0b7001e02ea736c3b71cd93bae2cc83fb094d0f661c286730e950f5e0c581ae81130f641aa83d6810f022400680869dd3018c04347878092102a3c2c00b0f0e1e12746c2b51d193b9e1de87629dcb185c2044ee3839e07ea770c2911dbf073c32881fa9dbb0ee43ae4edb8a1e144c2bf4ed9839e19140fd4ed781260a5c06d4ed585a20dca769c7050e712106024811e8f1b1e3442085568ec71cfc3b14ed185223b3e0e781f69d930f8c7644ecd87c6073402580289d9713d42bf4ec9882213742074e9b8c3a127c2084b7d8b3215fa003c00700023a6a3d6c89d0f5921d644d887491171e3c4454b7b96fa2dec2bf4ec78c4a012c2064ec590a6204a74dc0f71d36155a3e6c507152d1e4e3c987cc812f063c04b4ec390fa2102760c4b7096a0a8a75fc64f03f91efe2cb87be9d7b03641514ebb8726067a75cc115020600a275bc0ff021e00a275ac22d0545067e2cd819e9d67166428d4eb18b7a062c06c81b09d4306247504eaf8e7e16ec35587609d5b073c32881fe9d57203c3d0c8910f413aa62cd810b0a451ebe43e87ae90db22444364e9b9d361eb2753c89d10193a9632881fc9d4721b4448880e8fab228c3ea4ea18b3a0e340d04e9f8aae3a764068e9b913a20fa72fc59d1cbd1d7639f875c9d33203444e88629d2f1fa444c88a49d2b08b414f4e938f2a22a2748c119080e148a747c8ad113d3a361c583ce9d170d9c1534e8981560682743c1d103a60dca742c22d04dd39ce1cc8e729d0739e41e64e8181a606c2072c0e5035d1f9e45187e69cff0f9c1f4857e9cfb0b2473dc22d071e0dca73cc8a1100939de1c881091cb939d60d0819d0722047a739c2c1063539c62c887489cdf04440c14e6d831604f40d748578c42103a403c8b9079a1e5e3cb88068f071e0c42b85e49cd71d5c734c8b50fc3220c3f047db915e1f6a733c0e1005139960c581b09cc713d428e48a1914622823e1c8af0f851f2642a87c8915b22bc4564e6187120f3a72fc189015e1efe1c981a08f2b1e543df419f8312042c0cf4e5d8312067a72dc66906da15fa72cc4810989) (q (ReplayFast.packedGroup 6 0x36d440e864f0a61176e43c80651b4e057c6cb84410c5e21ec6da85271f0e207c4298867112a1edc18287130bb619523dbc87902be088c6c68065039e1eda449c2111b0114c643e87b51f2e14c2447c06500fd22360328082910309640ac487b839e0c9c75f441587ba105243cc15f199a089c6cb485984ea031a425c5bd08f61312421c59d1ea91ede3db81fc90770f6c3038f748f9f1f3c6c0466d87ba19b228ac5151e950fde1ed83f68f6f07dc325829109911ea603781cf064e3cda388c62f1e2d1a3e06880288d132a6c3cc466d8a52106a31dc561107622644254633812215fa309c6ab1dcd14c606e8161026107c61f280710a7210ba0afcdad03e2190c1f2815f0862365c3198d8103961a3c033842f0a4a3e3c29886010c2e18543098da31b6636bc1ed85050d1236d437087110c761c4c447889d10b220342f2866d07f11c4601580828d1318cc6c08d971b5a14c430a8db30c2e368c28281f102be10c432183e50d1e019c2178f8f0e4e3edc3c745319b2e18cc6c081f11b5a190c0af843107ca1a3c033842f1f1e14942988db50c7608246c686c50d721b3c6d78db11b6e198c3a887110f521a22298c1f102be10c434780671f6e07c41f2815f086236b43968db31e0a190c3478067085e1c9c2988d970c6636047c7878f007e150c20687b18b3214723c7cdb31b2e356c17f851f05ce2b32347c63310863602207c049081e103428a84cc8c67365c6d681f10c860f940af8431039e01cc21785250f1e07ec0fe83050e4e36d43198db30dc21a3c6ad82ff02de0b9c7bd8d5b1b66368c282851f1eda2a3444681451002359c3d880f68d1f01cc7db463384ea36b43988db70d4236c431987510e221a3c3d4c89310fa21ea3c7c1f11b5a01cc6cb8ccd110207c46cb8ccd0f523dc43e78db51b6218cc6d986e11b5a057c2268da30c2e07c403981750c8610c41f2842f0a4a1c4c44b88010f6e1e3c27a8533081e359c02480511f451e3e0f88dad0c86057c21883e500e610bc2268da30c2e16d43c78dad03e201cc7d088789ee336b40af81f100e610c432183e5085e3c563938fb28f5336b40f880731b2e1ea4440cf8510f308846c647a99b5a1cb46da87311b6e07c46d887a90f9f0c147d947a98ea218cc6d681f100e6190c0af843107ca10bc2928711112621f443d8ed904ea1a3a3c7c4cb0ace11ec2068f151dc907c66cb8f7103e233340328d8100c6359c1868da70c7a072c0308d45009a0f746d685291f2a363435c8db105061e3a0f8cda70886057a064c2770c7a072c1ee8f9110f22204448880110361f3c3d4841d03e204ac0644f959ee201941048d809f23198c346486b913a21aa7b8cf711b4d1e3e3c781f09ee3057c21a8da30862110c7bb8ccc899b11ec2bf44c9899215bc2664f6d8c1a142c37d4a9b818e2a5e44d87a4908b091c305848d1f491fde004812c851f22bc3fb835282bf057c14780731b02019c421cf9519990a3e0af828f1b5903de06e81610a0e00d407b428f9b4e0f740268d97051e018c03280611ace36046a2830d0c7a05a4294841b103a21f43da81a702650a3e6cb8ccd051e083c6c0428f9b2e0134037806b1ace35146d38529199a05d41478db50e5e36dc42180051eda17243db8fb90ab1210e294817500f21e7440088451f3517662ec8f168a5b1e744008821082f0f7420b44158a5a0c447b8428f86223e420afc28f199a36b420a864307ca118421785251b2e057c29c85331b6a3eec042803f0076368c6ad850702de2a5c2ab8fb50a361c1442187310b262a2c4298db715360cdc44a87670e213eee32183e508c210bc0af8d97028a3ecc6c08f8f14913ece0e78ea482bf365c32183e508c210bc2da8d67102e021401f803b1b46356c0af8fb50e5a14fc28384f5152d205e7db817c8c731c9c197452382ee021220ac28f199a36b46d38d971f66205c32d8467082a36040b98fbb1f7a368c6cb8d5b0a0e18e46da872d1b660bfc1738a8d0a3f147c2b285228c7318f41ee8527061e3efa20acd9702e6073c0fe83271b6a149c31c830507ba10527dfc507006a155c41f8843113a214c406889507ee176c38948179b4e3ecc7dd8d971f7e3604042803b1ab605bc7da872d102e36d27dfcda7039e19140fe8085064e00fc01d8db51b46356c293850702de2a5c54c84f50a36158c29d4fbb9b2e05740bb8d5b1f76360440b8db50e5e1cb46db85d51b660bfc2e482e71485205e31e805f0a4e0c3c40b8f869f7705741ee81cf0c8a07f418283271b6a18e42938415882a205e40f881710a6226c44a883d0e263e6c3708fba9f7b00ec03f4fbb9b661cc46db4fb38cc23eca7dcc80110893ece6b38d971f6605740af8d5b007602127d9cd671b4e3ecc6c08d97061a18f402e83dd0a52106c40e887d0f6a04c406e8d5b1f6f00ec0414fb59ab6365c6d982ff05ce2a2a7d9c645039e07f46b38da70a5229947d8c7270a8105ae0b58d5a9f5f206c44887a701853eb61f1840e9f573c5c0638f6b10353e4e2cd819c8d1715d42b7853a8bbb203444e805f1f250cc62ee85db0bb214b41988311103e1a2c3894fa984ea1a327d3c47b09953e3e187830d1f1e36d27d2c6630ce906be0d78f3c9f47356c06e81309f430a4476c4f9f8be217cc01444a18942125c2bf4f9d8c6a3c5a7cdc5c90ab13e6638b85fe9f2f) (ReplayFast.packedGroup 6 0x91c0508eab07e9103e451840f14193a062438ef49ce336dc77a45138a26283226ac7871e1e13522acce710ab139f628383f28ab3171c0b18558912b00d40458489112939d60b1852913b939ce1dc8372818b022c062889c9ce33b0c40e4e5b8c0619526dbc80f0f47208c2e384d4813f135404f87a3106536d677e87869b673e0444ec033113936c630683f686670d541994daf807e185c2064dad83560edc1dd8ece9b530e3472e4da7876206aa6d1c0351e0d365e1db81aa9b1b0b2c0734d818072020a6b4c30d1401359e16780e6910322046cc8d7f041a36226adc59d0339351628d8575094d34ce2838ae4999b14a42958da897b30a4c3d24bd789aa208c4074bd3881a102c310851c90af16cc0d645178a2e215a566c0670f692a3623f809695072f4c5ea857e915f0c0c00548a38b7a06b22ecc30d061e35a20d8c5d907e903160d880c4913b122477a46e58e7a1b9439d489b8c3a103244cc56d0aea131a448c483005122163be8088910716cc73248819102363c1048d82910308441118d7c8a273bc42d7851290f7132443cc29310bf192c771485d8ef6022242dc5bd077e399242ac7af0015054e0a98157076e16f473248538ca210ba3dac643085d103e77885af0f6903261f1840e80b30164064485180ba3dca427c1891ce921363a18e5a82670f8c0994849807201fa423c5991d2120be2ce8e8883bb07240ee4195830a06521f8c3db07e10fce1ed83f287f30f6c1fc4829866a39ca0d4c1870351106e1ee841a90130eec740441d87ba10720fec44b03f91f2e40487ca8f8320243e047f990aa1fe2400c85510511e4640087908f4720043d1479d90021e7223cc85308f1207e429881e904f220c41346119132184206fc89901bd1fa644c87e88f9f228c3e7478b91461e2a3fdc8af0ff51fb645787ec90472244417479f913a1e7a3c0c89b0f011b8e44286e28c23217c30845e590ba1792406c85b0bc9158642885608ffb21342b047fb908e15823fcc84f0ac11f3e424856088f3208c23c43538ff60d4a3d5c7fd06a51e2e3fc835281bf1eac06f400b8f16002a3c4c78900151e063c0800a8f231e4400547bf83123e4a3dbc05b1f391ea62218f1083d707340f547a5839e3c4a3c7c73f1eb91e1e02f8f188ec30f8c3c3475f875e3a323adc3e31d351bc61f18ee48d5701ac76b466983121efa073c18d01cd18b63a086f0846f074411b46138e7e1d6a2edc73f0ebd14de39f876083f3073c0fc419b8312066a0cec1890339068e0c481a283d307340f441e5839a07920f3c1cd03cd102e1f1840a88230f8c20845318e8619a2217c3e5085d0b4e0e982d28a030fa428041e3839a078a0d6c18b035906ce0c581b28357062c0d5450f870e39c2206c3e3081910261f18408864f01bc43d42738b76184a0f8c64d03e107de0358fa081771cfc05d416b80e63ab20afc3e31d8d04ce24d840c819707dc099816b10f2032c031815f0ca61edc23541f78f4a04ce0b58da70266017c6c081cf00b6351443c80cb00c62f5c0af81771ab6365c111887b1b1a36d40fd82910a4e192c0fb8145027a3d3c79e85631a6606740c989f483ff04d401441b1952e202a0b5c1b102ba05ac5468878836321e40af85db0ca2365c13980cb036221e403183e50bb6194421785371b2e073c5eb815f17b2088c3168ea51b1a132c1918145064a159c23d81ff010a22046d1803b1a6606742258d5b03262a0a0ffc1b1019619440f8887900c60f94217853702be194c5eb8bd90a1e1ce20d8c3e510f2032c0318bd70a6236040e78651064e00ec07081770052107c7a181ff0b7a033c0d8462d839e21e4065806302be088c7c1432790f214c46c086510f9e057c22d8da30862356c28381fd101a227441f85570a4a2b346d18d5b0a0e032c0af862d0c5636d46d887a9064e1aac3c786e50e512b360af881383fa204c42988670c0e1952546c03b10f22a6c06547cf8a621f3a065c15f1b2e21e46b380cb00ba369c2ed80571a8a1944139c1fb044636320fdc065039e0a440fd426d84da0d6413945138ace132a287c03f07ca18842a1840d0a26143c26640cb90f2032c0af844b1b4600fc2ed84311119224e35086d6907703a40be47f79e0e3a742ad47b3889620ea3d2c08710f1032e0af8d97112621e4099806707ca073c3288a8d1d4a07ec1498291019610bc2da84cb0aea1c9c29f40cb951a04cc43c8d9708b6368c0af8607039e04cc328887900ce07ec1498db10c560a446a282751d4a0c146b381690caa218444d81a70f4a1ecc3fb80ca951b36340af82231b2d07f601a883a826704cc0fe816a882b00fc23541fd882a359c43c803b00c607f243ec5630f6b159c263441582c604ca198c3b51cf907f6099815d00fd04ce0af8d971126365c0998acd1b1904ce43c8065039e057c6d3862f07ba110420a8a8d02ee359c294841b103a21f43da83310c9e07f40fd830505223e24099433190f2057c6d38441082a2a340bb8d670a5218bc1ee841b103e214c4338d971b6a0cc432a4acd8446057a54dc06300fd2a362988d8110f201947de84148f4f22443d380c4912f036c15e8f3d01261b2413848958326027a3dbc03f00fd1c4e23d84aa882b10542edcd810a63057c1088d96882b369c0af8d970882356c31783dd10f2073c03285db1ace037429484150836))) (q (q (ReplayFast.packedGroup 6 0xfca018c2151c51002e0058d3f0072027c72280670062175c72a409f813e002c69f8039024a03744468dea81bb002406e8e16824b002470b81251caa04b41068dea825b019420541259af63554234840f1ca1027e0048e17013e37ac06ec2091c51027e030800b1a7e00e404681cf013e39141f286511f6600a477183b501870b3c196409f80c20a6c72b800b1a7e00e40418431011a35ec0048ca9194e017429486350836206475380311caa119c19886451c7a36ec771860f006e0fd414b8485016a3ca41c9826a80af14a421d841a8017002c6aa805700c202640048e17010600fc01e8e3d1b7609b41208f111431015e0058d5500c2002470b80571c8a118422f8e550dae083414d8dea80af35ec20985290a82015c0188e5480af026423384691c7a3944254848914d900c60048e17044638a2005cd7b0116027c2188125034a002c02b803b006201fa02bc0570012385c03380651c8a37ac294863d04ee3ebc20d4031817a002470b807b1b5a06ac71483c51bd60eec1d88f1e801706940048e17011635ec6b180dd02c200c42ac8057117622fc005878906063dac096812f01860c14294827504ee39140b58dea8ab3358c0048e17017a026403d8dad0356064c6f58355077609dc0cd89e6824b027c092807d00f6102e0048e171952329c7148215044608246dd83f39caa37ac198c6450c32091632f8ee303d20cc40f34125813e022c6bd8057024a39142a08e74839318940f441258132116c230845f1c7a395472884a907b600cc244889d11da281c4ec880b024a1e0204fc09f010d03de15689cc813f002470b80bd013235ec41d8d63007638a41e281a70392280c0448765013e0e2c1e7836104dd027e0048e171af6069c1e28a0301ee36ec05e8ca5013e091411e83f31cc2078a1f9c397075e0eb41d989fd1402283c13d83091e661d4a0e4c1ab035a215c1d885b914aa29742a58a5a81ef02f404c81d5048209b404fca171b4e27ea004c5591aaa00246b183f31bd6019404f84310816214404180871c7a00f401c8dbb1a7e072404584351c8a3ecc42981451af638a402b82e301ed102e2058e508f67069c503440b956e027e1f98deb17b2395c2ac8d55013e39143db881b1046102c7468e5088170fcc6f5806510a238f40048d63081634fc01885591aaa2f6472b809f1c8a1edc40c8ea70f661b4472a4851807e1194041440b8ab235541f98deb17b2395c04f8e450f6e206475380650012358c01c8083081611a42328e5503fa38f2300c62503cd102e04f855907e621ec6f5409f87e637ac5ec8e5700ca00246b1809f1a7e00e4041845b08c238f472a862b1025027e1f98deb1f660c1403280091ac615646aa808b0062027c22f88530106021c292803f007a05740a28e3d1b7635ec1ed81c900ae03744578130813f39442e380091ac6064c2ac8d551ca20fcc6f5803101160264032809f090a122471e803f08b6102c42987bf1eca2aaa1f9cdb30012358c7878e5510a2018c7a78e3d006a141c7a5846908c23944722878710323a9c1fb83f30c02183c2448dbb1a7e00f47aac25f03cd3d2e42880631e9521467878e551af62144722806708c23d2e041803d1b76080c71448518012358c0b080dd1b6615646aa863d0a52069c4284f438cda14a43c6c78d10393c4e01e81e29b6710c46d98e550882112c7228e3d00ce3dda6d9cab710ab1b4472840f7806a0f6c06e885501ed2ade218855909a2114421d84471caa391471e80670f6a36bc35c87a78b6a3e9a004c03b001235ec289c06302ee01fa004c123007615646aa81a70a2639446d98e450a8214a40048e5508d222346f58e29065e0c344518ab6801336cc72285290ab235540d3816300ae1104317866d10a2206c00487a69b67144c728803b00ce3d0a289c03b0ab235542898e55081e39143d7c0670baf118404145138b8e15646aa84d1034e048c2078e4500ce15647878deb17b236b4289440f8b8e13440d381230826103a2acc0610f5e38f401f8f4f010601fc72a843108ca116c7a58e511c8a175c6b181771af614a42ac866c8baf03a403087af1c7a3d3c72a8f131a7e00fc04184651ca238a47aa85c7032636ec31281e704ba066c2eb89f68f5f38a47ae843100c232a46538f551b7600f43d78e551e263d2c1088d3f1bd607ec14885e70ca23b3c0f381e91c8a0b2412e825706e60c946bd805d09ca3c5c6d98e508f5f018401e807f1eba10c41f5846108d218647228e5103ce07a412f82d51a7e12a424487af1ac605dc6bd85410a5229b23d7c03302ba141c73e87af10213d760308083007a36ec7148f55843a080c72a81f71bd53c4622384351e2239423d7c7af032603e27a7c03f08ce020a7a5c6290c6207ec6f54f4388be020a789c08d00720184789807f1b76097c7ad80b501623cde08483911e33167472e4f13843a38a2788c4b71c893c3e1088e28895f1fbc18d44a98952159c2574e7d806a39f2782c67f0dad217e779847b0ac6131214dc29b10bd3bd6014814701b519b602e866c9de309d43d24ee7806612240d84ee58fae1eaa0d8c4d7105a20ac7538efd03613b5e16482f89d8f193c7714ebf8ada15d42654ead90c61952755c5730afa131a43dc06510f53a9644e84891b6d3a7674c86549d370ec41ea4e9190ca208c746c5c709b53a26305808b0066) (ReplayFast.packedGroup 6 0xbfa7ebc379055a3f5a7f1c3bd054b1c7c2db85da85430a941b082a09fc316d409c853e9fbf042c3df4fa187223e827eec76f1fb71c7c3c742738e3e09ca7ecc2ab1faf08ac1284a498d3e29223e9ca050b1216bc3e94f1f8216146a770c143030129261de85369433165c73b47d393de06dc52a45898b12281478f877f1dc20e3442e8a19030e3f5c04c819b1d4204247ed8a3b074e08ac0eb837f0552292453087d30ce609327ebcfd9030e3f6c1d3838503363f5c51d877b1f860d7c74f82f90e0621627ebcfdb04563f5a7ecc187021228ec7ed837f04563f627edc2b914553f667eb83970ef60f4a7ebc2a903ae092c3e98a498ef62b346bd8a488f570b040f783370f553f5632781f89fa703ec7e8c4fd01cd3f3e04e8d409f9b1df41e94fcb80d63b3a7e4c3ab0b561d5a7e3c7e905d93f1624180969f4304240cd4d638c3e079a3e0c3831ac61be43e088ab1f413f0e1c483d29e5f3cbc3ac4fc1851e1f4c1264fbf80de3b3a0f2c61f03c91eae1d181870f553c7e5028fbf037a275a3d5c3530f561fc43f08f1e9f7f299c3bd8a0513ae06d478889ee9f7b07bc1424fbb89d617527a2c77b15990b7616e81948eff1dfc7a24e939f423a4c0ca4fb98b6217427dac0e903353ebe1c683d28fb31f643ca81949f470ebc15c83d49f4319cc2c6874c9f3b16c43b885d087b316341ec45af8b2e16ba7cdc47b094908ee1a8823b05d93e5e1608f958df23dc27c9c76f0d3e3b727c4c3cd069a0bba33cc67d0cf217fa7c1c39f0ea93dee1a08f029eef1de47a2c4e70ba939461d683ce94d30e0437c87488b13281473a8a55036e16244f7466985920bf22c4c1b707263e142cb8e511cba3e0c0848f770b12292416083351ef516260db8f851ca23e0c1c985971cba042475d8a631eee397c47388eb0cd20e747c482bf1ca20504530858906ee06040328f4506520d0451583b9055e29a43b48f8f9d061d227c4cf7706823dea7c2c1bf14cd3e0e1c985971cba042451d4f7b93de28ec1c98e5f1d76165c72e8a6114c603a42c48f710eca1da42e885b114d13dde4f78a3b1d761be453148019002123a7bac31b1e5e1d527b9c1110a3919a63348e5d0082028c07d80289ee30e046f587489ecb18842064f5f8c9607e22d7c5af09ce173a7aec8ad0ead3d2e350829e9e7713e40734f33840a371278fc317034e0a12788c5971ebd3c3e1d987731e1b0e2c1e94ee194ce06e44f74e9f82120bf26d9c38b056a36ca74bc4f50a793a3621485fe9cfb07bc18c4e7585762172733c11105f9395e03580288fe71f843f94e558b2e1dfc7af4e51940a06ec4eb4e458b6639b271ecf51049938a616081ef0f56385e3f082869bd73a5c1774dbb86ce09aa45bc1171cb91fe63fc88b69b670ebc1ea4db18e1e1d526d6c77d1aa935ee160828e8b5b16b42e84d6386fe162404e80f3032935562c985d090032004454489b8a3a1464024889a9a7f011c0f14d298c320792654c1e503c6179c0068ee2994b165c0d04acd875a0f4a55bc16f0a0e00d474f83f69557186401e81e691db118456648bb80d2399a145c3a105161f843d5450b8a1636c214dc06b053521ee14787d304a1037e06f835290b3010c0f348558c4607923c4c6250f1120ee00681e88dd31ba416942458c4a012c1224667808e188c17b81e880a7189402584108013014c70b8e2900120884694405380a6002469486b911d908de33382368f13012c7d646899d320fd2099c4570265156630b84630265145e024851682670114099447d8c2e22ba21fc60f07e9103e23e853088170b2419641659b6a1e62029ce57001234a40b288591caa102c0298d3f00861562205c40b0f12385a205c0091a52085c6dd804b089a38f2029c0091a52014c70b82211c51014e42c8e55005600340048d29081e37ac1028dbb0096011c71e8d63081e37ac21f8e450c6e0024694805302da102a21fc689001234a4029843f00f11a26004816d1a5110fe3cd87991d4e2a5c21f8d55096e39442448e7c887f002469480530837022c14180c6881f002469481f71db2355413a804f0116103c3448078881f002469481751c51059672b80091a52103c69f816511da106c6dd80091a5232a46538e290442083c70b8deb066201cc3688e45087e39423c4c0091a52114c42a441b8012106c6944165801234a43c488591caa15640048d291952329c0b28d7b107601bc1984165801234a40b28e2890b3002445d8d288f130024694802d10f639143c48d55009e01e43cd87990f3e2a5c42c88ed9caa22ee1138e2890b30024694808b009e22ec6dd82051bd601cc42c8ed891770024694802d1952329c30c81e70472028424288af1c7a122472886d11c2e082c6f58073066122be22c840c8f13002469488af0f123952457c06d001234a410982251bd63b8470b487b80121e0469447898f12385c0fb883b9bd6083c7144789801234a46548ca70416085c6f58dbb00d60cc23c0c63500aa00b4205c40b1e2d103e0048d29081e15666dd841b843638a2207ce29001234a411082271c2e395412f812488173c3403c43f38c4607a214bc5630a7d05861c78e84825f04e4073412d807a019419841258c32079a005c4f51e750026004800a81bb064c4f2409f8a0e0fda018c0631e9d002603180091c2e32a465380311b7600f471482230412)) (q (ReplayFast.packedGroup 6 0x2136608803b170e2cec2b585790a0e146c3618c191df61224535478183ba2cec0248b87007e2c0c0b6884d007e2c0c2188459182a1e043568c24909b00fc58186c31832114c3c141dd92b207744268c11007e2c0c0258968909b077459d8c2112b215f42b5857907d61234256884d04922f1c0238b870a36141c535484d8ad615f41f584ad03ba2cec610848d12b20d6c1b6826f12b6011c5c383eb1099256e2b5857d07d612b40ee8b3b184212344ac835b06da09bc4ad8b0312d32f1c10d8c0c92b70624552803b03262e1a3c9c48914351e0e0c5858883bb07744ac8783163600f45ef821518811e0e0ee8221188107764ac835b06da09bc2be856b03ba1e0c4ad824712d200fc256879312d640345978469043231624b5c24712d51e4e2b5803f007615f4256895b048e1e4c2468ac915962dec2238b8f096a2e4a3c9c03f0f252cbe8048a1a92d30d6c1b6826f12b207743c1895b165e25a4246900d0d6e2dca4b4c78303ba25641ad836d04de256c5978969096a2c3c1238b7b17152e7e04580a096f715f42b583eb086a12b4564496992b207743c1835b06da09bc4ad8b2f0afa15ac5bd83eb091a12b44b44b7ba01a2c2c2318b7384322c5a4b4c95903ba1e0c1ad836d04de25a44ad4b2f848e0d6c1b6826f0afa15ac2558b130916286a565c18916f5256e2be856b15de00fc01e803b095a300c5998219169e1adc8048b2f168621362b585790a36141c56547838f06088459f478383ba25643c1895b173e213411284bb16e52136112884d18b2012c10b8bda909b10e44264b9f896a0894638495b8afa15ac2558783048e0d6c1b6826f1436122c1128c808f07085c3c188738442082c5f647838442077431f895906b60db41378ee3179a1a543c1484d891a3a223c1c01506b60da402386191a521f4437f82fc83bb07741108b3f188a15ac2be89590ae615e4426836d06c6256c14f81dd042e08941108873095a0a8c0158013002a0d6c137878312d212348024969848e286a3c1c78318b2182c422848d087221a64388ec507e91e0e31a83dd048e198c3228bcd186618643058845091a17fc43489690dbe1e0a439c04b179907764ac81dd10e60fac5c5d00d16af0854583487383ba2bbc123835b06da09bc2be856b095a25ac58541dd92b200fc1ad836d04de2d5c0ee8793a01a085461941dd86da256401e8c030ad615f401f84ad007600ac1ad826f03ba25ac59941dd842a07742468b3e83bb182c3318189154a19d443888731d8a1e4c1fc81dd01e62e2a5abc57d031215ac5ab8b1f048e00fc01d84ad18c22e7c2468b7aa01b4034025803f15f54036585803d17a1402e40f887ea00b314425b900892b7256c805900d15f640141128ee30c8a2f6a806d00b12b6401410b82191dc6191458b500b92b6402c599821904022d3c76c8b36a01715ac2be8959007e12b41ad836d04de256c601803f201625ac5e8500b807e08641008a1b091a316476c8bf096f7064c552495b8ad615f40c7818d1d9a12b44ac803d06b60db4137895b15de082c59b8ee30c8a08945a7495b848e256c4b5c48d1435256e585820b17e23b8c322822518b125661ad836d04de25b44ad835b06da09bc0c68363031e25ac4ac829f039e00a460188d292b3300c4ac8fff0afa06342b9818f16f6073c014900187ca133a601cc0320022d4a601c241048e2f7a5bdcb7b04f609dc6014b7b8afa15cc2b5857916c209e45bd4fff831e062c06d496b92b60d6c1b6826f0afa06341b1856b031e062c6108b3b184a2f1c4b58249095a0f8c01481cf053e2fa44ac828301b62d924adc35b06da09bc2be818d0ad6063c4ad8c2116763ffc5e3896b095612b41f18029039e2fa410386b7183925ae5e38249031a063c4b5848b091a306460883e30052073c2f68be9081a11941028b029fff0d6c1b6826f12d9256e1ad836d04de3ffc4ad857d0ad640344b690030d6e12ac805496d831a063c4b6500d966e08041068b33024a2d3a805c18d031e091c4b5900909163b345fb8201019525b60f381cd0bd600a24b5c18d031e25ac4b68028a01340242458487168540265a5848d18a940168028201042e2bfa802cbc304162bea801d003043208345e1500397b608045fd4fff86b60db4137895b031a063c5ff8fff005207348014fff86b60db4137895b17fe3ffc801c20117bd256e2be818d0ad6063c0e7802907c617ac256895b16a6400c0f38bdea0070f8c62e824112da122464282190d6e324a4adc56b0afa0f8c256895b048625b48019005200f08645a750058ad615f41f184ad048625b48018b43090e1adc5a5500387c612342458c5504321adc62c495b8bd60f8c4ad824712da12340f38bd092b7079c5994959831a063c4ad8959005140061218b329fff17ac0f3478d8a4e1e347c346778cee19ec2ff4ffd945e153c5154ffb87d20f9429e461b8c3a186c28c40958b360254046857f06ba06827fcc4e907fe11ca7fbc1c5038e27227fac149029a00a27f9c3e307ce12927f8c3b70b72053c1eb4fef876e04f40d54fed8b7204fc0d64feb8b7204fc1eb4fe9876e052c0d544258cb2109423543498156068a12ac5750ade14fa127c2550692093a7d3c4e11f4d2aee2d185a515753e164f681b914051f4e71b8d1d087238fa2c4c589140a1f4c7c28a549fcf16ec2ed4fe58212) (ReplayFast.packedGroup 6 0x2b9c0ee829505222ffc26283e5161e3174244844917be081c64984470bae2c3c62e856b0af200ec5cd8b0b0a3634ca585c461040e324a224c18d031e2c92149c44909a215f42b5809909560a4c58d8573017a131c5878c5d091210c42308c93134f36dc44e444989a215f42b5809909560a4c58d8573017a131c5878c5d0912019c0ee83e509962c2c5ff818d031e1124014803d17be081c35c8c928893269c35c844919252c3e033803f1676116c2f6840c96170a4c58d80bd09a215f404c857300ca07745ec84ca852702f4268857d013215cc58582931dee0372149cb0b017a13442be8573099602f4268857d0ae60a4c43984c696172ffc57bc20f18812bce5ff821319252b9e0c7818b00c2036a565c57d0ae621cc26249698caa3a6444e484d840e032a271c189031621340c4818b09c5256e50681b513ed24362c883870e9521ce0398ede909b21344f181bf13ed21360e281b714191e4e06e879315e601ac57f8b8f16051e4e06e8793161e01c457b8b0300e62bfc13b8363017a0db414e818b034e27f23c9cb0301ba1e4c0378b8f15fd1e4e20985730af2062c57b853d034e14a450547818e3e14ea2e2c1890316231c46681b711c9138e7c28a5c887b138c225843c89c731442208c58887b10d463843d58c3a00fc232878081bb1e4c2e284e310e6213401d803d01ba171410c8b3316fe0d6c1b68873007a09a40c9843d0b8a07741ad818906c6279436382b107aa27b2426c7930b8a06340c7884d0051225629489b8909b062c4668189118e17ac0db88e5109a0d6c1b18e611ca207a432f900281bb03743c985c509c707340e7900281bb10f4439818d0312063c0c580dd0052020c27188c7119a06e448240dd90e61e4c5a785c506da0d6c01e803b04d22f6c5cb8241031203723c9c969087b07743c9843d112a1ab46404895887a17141118c38887b21cc58f81cf1676256c44a890d087a1124628490d912a256c58f87930c963b8c13a890d0d0621cc0e78b3b03da2b2c6288b0b0c5e016c5734acb831e063458f81cf159600a4486857d0ad621cc59d84a716512b2e2e2895b03ba2c7c43981cf16761e4c356890d1d4a2b2a44ac5c512b6077458f8873039e2cec3c986ad053624340c6818f07ca00a401e803b1596227440787a104322d7c44a8b7e959700f45a1495b83ba2c7c2be856b10e6073c59d84a70f261ab414d85c5121a0db40c6835b031e31642448eab07ca00a401e803b04d22f6c5cb8241159524363c981dd121a1ab45a7490d8b8a2c7c3c9829b10e6073c2be818d0ae6063c486803d00520f94263490d84322cca3c9cb4710e62c7c0e785c5031a063c3c98c8112b60f94014803d0432032a3c9c873163e073c2be818d0ae6063c3c9803d165d1e4e2e28873163e2d1c486857d0ad6073c59d84a706da0d6c1348b4b0f262d0e62c821917a12cbe0148a8387ca1312486c23916262d0c0e78b3b165e24342248b4f04822f6a486c1cf16762cbc0c6818f121a2a0c1f2802900562d2c12084891ce22f6a5a5d00716652d1e2be8873163e15cc322865f168e13125a1cb4b0482032a597cb2f16852d1e1b1836911da11840438aef828a2bba59fc03b02f92c7e1b68363031e062c58f8b3f053e036a59fcb1f031e062c35080da950715f42b9856b0af22d1c1208a82967706340c783e3007e00a258fc5c5163e07742be857320061ab42654b378bf21a02597c24117a12c7e58f818f031a3b342be856b094e21cc2e28b2f166e082459f4b2f831e06340e6803d00523b345948bf1041230ca594c48911e52c960e6803d00512c7e5fb85c5041230e2589c03d12d92436209895a90e721cc59d857d0ae613142e281dd121a1ab45974b0b98c22dac14d8bf090e717144868b2f03ba1ab44398b1316762c2c226845318a92c4e330878295df1c9c196487390e611643c148738b8a2cec0ee887306b60db40c7818d1d9a09a4577818f031a3b34229821701952bbe22c8853031e06341f281cf00520fac5778b1f201a09047d986c11fba1c9c5948a230ea22c92585cb13088e2c2a439c87315fe17145c7c209160d21ce43985c4971708845f64b3b921a25a459d4b878afa15cc2674b7b842e08845e64b73888611346284b3b8b8a2cbe58b8ae9844230f2573c08b1f5526ce47e854511ed256e2be8573098924de10c8afa923f01247ab490d8b8a08944864913831a0624023811c921b088c58345c58b8a3074606890d044e2c0a486c5c5183a303448681cd122524362e28c1d1676247c606835b06c60f3c486491f8b8a30740ee87830896256c4d9490d82e606340c78937121a00a401e8913843a2f1a486c1890316243448981b7123d24de0c681890ad615e40c7807d00520f8c2f58c11043a2f1c0f48ae7170e146c0c98507126d2b9e1f28c1507c630442b981770cce04445d78ffb185214a428289b8954b2f1c1038be8936710c42258451182230644b5c61d0f01256e01f8c108f03126420645c5967607742be818d0ad6063c3c0895b00520f8c60889691832129c24486c1183215cc2b58c2f0b9a17144d949698d8607724adc1cf17d207345e38203181921360c6818f1f3d1e060ee86c30f0230444268b03089a077459d8c191df612243308c190ae615ac3608c2f0b9a171457349598ea22ba2426c781109a07722f7c5ef0d01)))) (q (q (ReplayFast.packedGroup 6 0x77624c815e80130024149841906d207743c98b03162e099c49b441986d210641138225181910665748c1c86d31ab41b4826701ba07743c9841900d601cc5c3441988322e2c5f444198416083c60642678086099a1b4c1dd06d22c0c5ab8afa86d30da45bd8bc686d3086c10b8c0c8527002436282928057011c015435b809600aa149c00903ba0da41ad829308790d6e583835b162d0da60ee802b0d960da4006887908310da61b48b1715fe084458344198ae615f456584ca86db10647b6436986d20db221ecc3d043e2f32149c22705250db661e821317d90da6113820f17f50d6e10e822715f50a4e58b821b17b507760ee835b0526062c2c486c5039e019459d843d07ca3ecc22e8b1f0076021c1b1c14502f90d6e0ee844906b6244c362896c85270d6c0ee8449031a15cc2b5818f06c6244c4b684690b9e0da410180cb0b8e05cc14943698ad615cc2e78bf70b8e05cc0c6818f05272404149807b00fa2414014436386b615cc2b5836307ca117c58f85cf00fa05cc149436383ba2f640328783170d0d6e0ee857d0ae6062c1b48bd90d8a0d8c2c4835b06da1b2c262436d8ae615ac22f84e286c730f403281cf1676112c619435b86c60d6c36483d286d3077422489130d8a30f20eec36d06c6062c24e81dd00c2019414e8369176630345b38bed034e09dc4fe436983ba0da41b1849d00ca0ca4030835b079e2a94285818b034e280c19d8a008a172d841048b6484cf187c13381e683bb037401c850b06c60d6c1e7818d031e171401481cf15ce07722e2c36306b60f3c2e2449d831a063c03180dd0072142c57981dd039e2cec01483e50bae12742354af380c6037401c836306b60f3c573c0830ae615ac23484e38b9e138a552cbab0412080c5d78449174d25b65ed820317f5244e489821d04222f0a489cbcd040e2fb244ac46b0105127624e8f268baf062c0418589007e10f2285c267162511765ec857d0ae63b7c429829108be132a224c03d00550a4e0c581891e4107768018aa5183900ae1308d6280130a4c642844900122f7c0158b1b08d2324c10e8c40805700245ef821b188100262eb8c5d089210c41498c85112a00340158043007a011c0ee8b1b1736002463a845d192605b40fe88150f3a084c03c8bff009e3b7c1488b768013225401e8b1b00aa011c5cd802b089210c40b68079112a112401e84130bae11bc62e80471736141c58d816d00aa00ac218879b1d4e142c0048ca0912b244c3338449086222546498293190a117463a8469163601544898b9b02da175c62e850700131cb43c6800892272254649861906b60da458784490526321422e8c7508d22c6c21885d718ba32847c5880b1dfa1ea465388111d8614142bc856b0a32244c620815d041e155c5ff852915cd22560e685d718ba11241498c85031a15cc2b58579031e25b458d845f18ea2bcc65085190a0a2c94489807b02ee00a45de8ffb11292c961498c85089225b458d8af30bae317422f8c750c5e181c0e68431031a0d6c1b4818f173600d404f880b1dfa19b45de8063005217ac587c2fd03d12bce2248293190a25b458d845f18ea175c62e8607086231043338b9b156e0844293852917fe329c573c327177925b6329896d18ea0f9458f8af292db175c03a86530892104c237478385223ffa2ebc293190a11242328b1b08c6324c1138c40889311243c1896d16ee01b403085d692db1e0c224896d177a018c03885d692db048c4b68bff06c60da40c581a718820ca46b4496d8f06112403980650baf175c63a44498892324c4b68c5d08961e0a4b6c4491926063c0c68ecd17be0f8c4b68029039e081c5ff496d831e06347668bdf0892324c01f821f1635112657384491b022c6a224cae708922ffc105820518422f7c021825f12d911261498c8506da0d8c3228ee308921b44760444985263214573855918ba062c2248c74961710e478b4ae78526321436881dc8baf110c58d444988721622149c57d0ae613442eb84c705262d4c573804507c611245ef8b1f17fe2c2c1008c2096172c2c26885d70ae615f426586b908a2324a585cae71616116c3c14b0b961e2c2c58d4b0f8bae2c3a58fc18d031e073c0398028961f15cc2be84d1098d2c2e2eb844917be13442be8573042e08146108bff00e62c2a573c4d10ad615f425285d708922f7c1498b5306da0d6c2b98ae71e4e09ac0068039163608145ff8b0b90f2132a2ebcb0f161630842248bdf09a22c7c0308b1b00d6175a58fc57d0ae6063c0c580db052a1312587c29316a613445858c2115ce063c0c5806d056e036a585c44905262d4c268836d06b60aa41358ae78afa06242b5818f016e02c402284a488930a4c5a984d10afa06342b5818f008611247668b0a88932b9c268857d0ae6131c1498b53008606240c784491842097c058444980c22c6c224820b17fd2c2e2528f2695ef02f42634ae780ce2c6c2248bff05262d4c2688ae704be082c610444989a215f42b98ef908912b9e021857d031215ac0c780b90c021292224c29316a6010c0e684d10afa06342b9818f00520f94263829316a6063c02184d10afa06340e6802907ca15cc14d84c48527134404c829316ee11245738bfe8893112457b8b1a95cf01ac0ee8acb852201ac43c8aca8baf08145ff444985262ddc268857d0ad60264255857300c2) (q (ReplayFast.packedGroup 6 0xecc815503f8456092a3bbc3b30eee3f0a81ec6610e7940ee79e800d1e9140e61d88e64a06f166425250358b7a3e9a819c5bd1cd912563e287c70f161f8424a503187623982817c21d1b893b9e2728ee6998f335c663821d19b940b62bb85690a3540ae3bb8e9e8d13123434450298fae092a812c13b11453cce8128d8f1e6633a2812d0250426087c6be502790da219217ac36705ea09aa812ccc9040e33527aac38f03be3d52811c3b107a540862b7901f8146025a80ec221044a082c6e8501b8e0a3b2280ccc931145405e21084c8a02b13ec38c86ff1849404e33c9011983217fa807c10d0105403621b8d0ea0130f5c0348e64a00f0e3c08980a90335401644f88ad161d06be0c581af035535368018b0904462c626a5c5630ace133a65eccbd1a9a352a801cb05181e089c60f4d4d844e3532800cc0f17d6083c5824fff883e3fee2da84c497f716d45fd4cb9997232fc10e8cc09fcf313c64e821d17cd3a663278e989fc322c45874fab80c201fc7b4c00f01b52a6e7b48a9a8ffb14042bf45378b76184c3fe85369f3304f47cc8aa4912316f464981b3099604ec4484f9f9bb2338c10d8d869cd339a43ac4edf8b7a0f5c76f8e649f330cb43278ee300d606aa7c8c1ef067e335a0abc06302ad3e2e00881569ee701947634f6d80ca197a7abc5051c3939ee1168ebc96af0eec73d467d8cfa2d5a75ec3bb1d793d560548268829f1c9c0a7832c8637049c18d4b978b362e5a790cf5f1e412bfe27a8afe815f02bc2ce87129e8f16e433084e5083e11c4235803f00fe018c06a8f3f913214f2793cfd502d63b3c03785409e4305ac7e584c89e371dbc74f4f0582521c3c18e4efb86fa1d223b1c69d0ec5157e2af87549d7b1a8475e4ef986be0b2c3a9cc931cc909fe13f87529def1c1408882fe9dcf19842384edf826a324a24fc0bb0d22127a5c7c47b095a2e3c3c44eab846a30625fdcbfb0a793a960ea82fa9d470d841384e9f8d3a321260ac06100d205ea07cc143084e150207ac0f9000a03d23aec5bd0d421d725f4c111059632823aec0d91f4d1a7e0e98c14877b0adc11683bd0d3e1d745f4864f1d292c0e09f8b029d3301ac7714e89865e21cc7d84e718e8608c41b94e57871e078438182fa86270c4c1434db78cc21ce20ffc13b03fd36c60ea86f305fd36be03080829ad31d943908fe6981b02bc6064d6383c21c0c17f4d338ede3b72653c2bd0db1328609a8f3a992703547a34c858b7614da18cc4f51ec109fe1a8827f06311a3e06b868e990306341658e7a850b0a141a88320985f034c6174c7583be043417f434982260d22638c1d505f131862748f0498bb077c7944c599e7a003479c4c5584e21b241344c518b7e39b22bec18f0afa1314265842301b531167518674988304040898028987b04f45814c3987f612a2619c3911e7d30be066802898530f9c8004c25859a18b21b6c36d1b45308617d82fd183b011c0f34c19890214c260ac2cb00511cd638187349823198436a4c0d8b3a068a601c11116d52ffe080802897f715d42624be9853e2fa41514bf7808a11ca5efce5d17be06825f8c39d07322ae25f6c0431e912fa6035865e97bf010405a4bdb87222f460d08e5d00823ce25e6c76f12d92f1e1668372978720c443f4bbd846217fa541c3e715052ece0228410975f007c0ab4bab80ca3b3a5d3c3fb09492e6e2df83bf0ec52e5e08b81a2964b166c5924b938ede3aba5c7c4dd0e252e2e1c980af04dd2e1e1db837296ff1f5c7eb4b7b80863d5245bc391116d2dde088851e80e301c40144b6b87f6147a5b3c5ff16ca07d41954b658e361c942ff4b618d261a642ff4b5f872239725abc38f056e0784116826a8d2b1a5434d85fe96a710cc77345d788aa175a5a7c469111910662268418812b062404a423b86fe08ea421c00f10852c5e3828b1695ff166c57f4b1f8c56396a2b5cb1f0ad52c2e02a8b0a969713f47f0409f89ea3c7a02ec3911d3d015e02e8056806b00d404f447987be11e2589c5ab16252c3e1d28b0e8c2716ec30945c580ce171221fc037087d29a62c58a68968f11347c548b78b3622da5a1c3b111052cee31a827b1f2120be0c4882e9013062c4044b33871a067a581c5bd16052c7e1f28b1e8c03012c300485380e6214a0f5c04b03d52cbe1d88fea965316cc2e84b259cba06840468eb8963704540d14b1785923cfa589c3ab0ea92c3e2d38db0960f16c41dc85da96070eec06c81b295ff045c57dc7050a392bce34f8ae98ede02ea2e6c14f1b2d137e2ca84df0b990c4e45687570ea6157c189828e95cf16fc1df85da95971c147b94aa5827a0edc194496d8d3a02ea4b5ce650b1124de14f82a3011a395a38ec38f1b760bea309c6a70e3a184a489c71f0e6d22be38f86128f271e4c26547fd8d4617fa3e6c4e10e251e4e79e806d09891d761de869f0eb9127e1df85bf0176176c34b8f98892b0c1c142431f892a127c2bf431d863e0d3418e478386961ff22ebc6071d3a3e2a2e2c45f1b0115ce47685b508c2185c2a18daf0b3213d426643f7806e183c1fb456b8c2e116445780731f5a1ed4285c59908f6002a070c06301c205dc0ab44e380ca193c1224369831a063c1b4449d836a06f44fb449989ba3d6222ec15b02f9112600e8f1a887b118c4b5441982da1f321b4c1cd008600a2149c45712d5) (ReplayFast.packedGroup 6 0x297a057c0af1dcd130644b82bc893b12744e581c313c5127624e81b9139112f650781bd13c10bd61c782f4823b0e3c067869f1cae0bf408e84ff1dd902be28085f5056e21cc1c787fd015e1dec36786c9084201b426084bd07ca13943b7847318c241ec66787931dde15f40f08053171e306480985650dfe2f1c6128b650781318636780cf0d3e31846634eed9dda04741b080252025318672b838f0ef6073412b8ecd20261bfc17e80fd1fed1ff605785010d9e107c26084bd09ca17042fa838f056e42dc0c587fd08e517d6057877b0a020af4180c0d91f0902be28086cf00da0f9427285f508e61dec1c886c9015e036406882b70d3e418485640af87220af418080af1e59225e06c90ac86030e4415e80af00a6104444b85ed019e310477c83008beb11cc1c88113008a066a280c4c1097a13942e085f50ef6198423986d70c3a19ac0048501082231840f38f8501b221cc663459fa03a167c106822319ad167e80e8cdd041233e2280c41f09ca004433084731ff218742cf87fd06ba0e3c280857e8ffb19840088ff90092012c2cf82f906d60b343fe475b87221a7c17e82fb039a31022fac5f50722139433086d708e61d6c30e84110946068285ec59d094917d61a481130722139433086d708e617d40cd50bb881a004c2ff4b378ce608ac82242cb8bda2cda097c2cb025d17be2f385ee97872f0c26b50b993f60ac450150b7801e003406d4bb394aa07144f74a2b94aa0abc51540b9802602e22fac61d1765140634085f50a0139ce033803d0105366601e8dae9b071cfc1648e72999f225c1c782bc998f333c6cc8d83040e087c6634d99999e089c1088cc69b07332c1098d7e999f333c6c182030436331a6c1cdd1040a33e2667cd991b06083c66750b5821a03f46494ff79fee27b40e189d49b8b3eb42544cd5a16a37046e2822719a942d685a8ce90422339285ac213041e37d2859c13f0a7934de69b848d1c053e167c281c5037e278a854ca2d055a286a838d0a920e228a2858c1bd123542be45083d89cfb0e8473e50ada15a06f40e38a02a15b272c0df89d4a15715d426750a9855e0ac450850498aa2298a29cc53920923fd25d7c017175d41c61558a168243006400681209b3b16a409581a88dfb1bf48384d9b9b361d446ce4ac3873e0e7456150a786aa176a143c2ab04560a1a852c60103ca3d6c25450a39d6e060a850ce8f0e95427e160907ea13b05040f9832e9ed33d6c69f819a813f166c04f4d43a0f6350c2ff408180c23da40404151a12a054284dc039030542662cd851aa0e702a4083819a9ac30e3481147f385c63582144c1ef05121fcc18e4157a0e6055a84bc03d00fd425600f801901b5351e10180ca9a87112401180da997332e41138d468ddb350c6a8821f1971130e26184bb08d50b4e37682d2851708ac14550938e121cea2afc59d020e157a403c807161d42461be833514d239e673c8f029ccf1c14733508f825603c2826c14300c2060216bc35f10b105e601c81788533061414c82d7032930361c98c0c9637166c1c980a916353de61d2904c8a4316e47bc41eb90aa07947ad81eb1a7e1482846c2831b95157e055819c84ff22b42af827ea1170df43a54deb9bd641f2840c7192101422627d857ea10f1c6427d853aa10b1c643918678a107166c00550818e4619da812cc93204a00a2375c64d0dd541fe115837f0f153a6e1c68e9a971719fc5c5431b85820ce418d507d87021d3216fc7d50f160b7c126507b8042006c06d4d69877235a26bdc3a11af53cbe0a3832c8ddf1bbc27e82d285db0b0417644ff89fe18b2190c3a51e5e0c8283cc62b0bad41de37c858b01de3dc283ac33905d541362d3904c9f8f0d4415f90749dcb0ec41e74b85825203c21a9cfc706a50a5605d829510b5190e32185fe8f732e143c542d986aa399216bc2e305b23b94125429986fe0b5a049c29901250b5e3dc87bd051e1f5c16b507586561e460f6828685af0d4416b824a81e30e943878f31161d03ae07580f10f210a3630c81e885130a341a782889d131c9c0a28e88987313a461c4d478436351a7caceb30aea3baa079c59101e63e5256dc21f1c4d072602581c895a72b4c568834115b52b4e19b833b15a541ce008801900fd41c638085fea0df0cdc6ec506d8086010417c506b86f209327c5d0691f1602d2834c017001a02d2833c023002a02c2832c039111914862cc84ad0aea1482831c39120c14146828803d05f1418608488591f41417e3508fa6a0bb0844671505b96461d1458e5059846602945465057883e3cfe2da8f3ea0ab13d4759c3fb1d6527164cf87691389414e0e881cf053d3d46240800a8e8f3d443a3505185f2412c0f3504f9ea2094a826c70f0eb12d9e16487030dfe2d9a7c6c7431f19052e7658f48828f052c0a38028978f1d045e34ecb8082010c17f4e7f8b323b2a11bc56709062f7a049c093046d0d262ce839106912ffe27e857e8ea716f473f8752908722dc1c881890b3a3cdc417884317fe2d7a746c4cb09921204746414f876e053a619c70518652166825885905f13a963798ea4a0970be431182fca093120c2674ef98b7a3be2823c39102260bfc021819aa08b0e1412890439ea21d325c3c2c9170d410617d837303aa08a4126431387521f6c189415180d2054213fc3a1115a1fb413f828ea057))) (q (q (ReplayFast.packedGroup 6 0x3c006807d2145225e1608b84912716f473689ea90773ac47c2471d866a0f32376c3ab03511b2665c86ec83f307e476785e710751b1e2cd8f1e8d4b0e8c6ce465181fe3282313c391162d18762c98b288a731a9475544cb874238a2264d053126d06c621981b0884701a477a441d883a2b7c2a88a90883b154c2a78a9286cf17ac2fb868086030e143a442f7838e243a11bc1bf216108c60a28fb0825f152c2a789b881fb03f4097416b8c4210420a9c3d9142d04ee2b8857b099503262da853c809b03240c18109009a1dec7c241198ada42aa08bc017001a02c206cc6510bfd0326026877b21590316022840c815f2a5406c4071864e14ea026c0af009a1af434c86a10d6a3102026c0af027616f47d380c9022e1b3c36982b7099205ac3bd86c900e2102408c84cb090630a40d28cc7039a097c0ef8423112e07fc0bf80fd05ee00a402680c5046208dc113820f08a6378a062c30102a6084466d8cb319b2031465d415399ba34940a98cc0860333dc67c8cf5197e031465a42378462089c1078de71bc629846ee42318462084c6ea8dd720f23732118cdd11aa238940a9c2831ff9045e057813b019216f47d38c29071e054c11880710e0a3b4c363871d059623cc0ef8111022e39944518361076e14e41378baf060108c609d80af0b7a054c73d80c90ef63e9c614838f081208dc36382cb023208c426785750906187426083670e721bfc0828629083a224c515441d871e0b2c4498cbd0c4e2a646748ced19d633c46738b1f00b6149c7be841c953305d410d82271c2638246c7852703be0bdc54c81ff02fd189e6fa8df719ca37e46f88df3163e3df4585461da02a14ec3918104846304ec05785bd02a6032473d823088474054214810482331c0c08c42379cf61324118c16b0981054e614838f0d9a195c32e872f0e621b0426582cb0aea3094082411983c2189a082c5ff0462404a064c5bd1f4e30a427290170cc23b9c2658473083e108c24082370e0a054c16c40718b7a30a4382818b099613242ba85670af6120c16c85190232041406488a30bda01c216cc5750ace14720a9c111020a054c451413b815e04ec16c86af0b7a1b1c26584811f4e132436086810e06187c39c8bed03e206aa16cc6af0b7a1b1c26584811f4e1b04340861d08e504ee05785bd027640e475882bc846f014c11b86ff0e0617fc0098410846f16f460c413b85b208dc36686bb0ef602bc2608eb1039e16f46148ff71fde3b3c00c800d02764062449c54f0a9629ca1b3c3271b2e3f5211bc0af05b21aec36684e11d620e442de84c110e608dc26742d9815e224c2de82d906cd317624184c691271b5c34c88931883173426043678cba1cc435a8c2118520b341b34c199cca2fb61af835505f517367af8fe91dc505ae0b585cd10a52e1e00f8011016902be05786bd0d6a2e1a165c1cd05952f6e46081c711c92e5e1c7826b18ba09ba5c7cf851e6e42b25c3c29b09812a0e5c7900291e71c740af851e8ec33b2c79446158ae215ec26244d387123c72057c0af0ef622dc7378ff6893b0e445cb43018166077c6dd906c85eb170424e414b83162e1a057c77b015e185485640af829602bc15b86d30d9e16f454182f51cda3f2c0678301198d0bd605786d30b7a2a0c06a80cf02960adc367877b1fee401c3ad869f0e563064663838f04be2f6a06cd04913ad02be05780d90ef6185206cc0af0296033c17a85bd1cda03647e584c085eb16f436687310d822a0c180871c815f1dec05790ac823b23cc26988ea815f1dec7fb814b200e047436680af0d8e035406c877b17da1cac17a8c410be23b8c3b08cd49883033c06c84c11833073c60c4bed8e723b1c260411d81aa033c2de877b02962a0c08e86d717da3fda60ccfcb076e3cba5f6c38f200e1d6c34f8bed05f231040e78cc697db099c5edc2f70335047606a80cf0cae1cbc39886c10e3a077c3ad811c8ec31d845154b8f9a9a08841128c3e8ec3154c460459f98823972260c59f19a90c060e681df03fe0602165c1d104d5052e3bd84c102962f6c30a414b89821dec0a584b90d9a185406c8e6d1f960c020a5c4c10ef602bc165847b02961b043b08f371f091d8623d85bd01b21314736816b060341c466a414b8dae2fb432e87311fca0bfc0a5810d1b890b2e260877b06020b2c30ac18302123e12165c2cb0c2a060a2f7c61f0d010c0605784c108121dec36b8731171e3e843b0830120e113063bd84c10bdd2fb63c490bd17da12a25edc0d9057917be3bd85ef21592a562a9854f13b517be05785ef09c211ec3bd85bd01b2035454184c5152a41c44398cd4952b1dec3da901506ce0e447fb4a61890e29822f7c77b015e17bc36984b90d9a12dc85680d9019e03547fb8bdb0aca30643958a9498333fdc83890470eb617ac2f881e71dc63cca2f7c77b0bde42b25c7cecb1e711ff64ea855114b117be057877b0b7a036406780d515060af483887fd0dae17bc7718cd48ffb1dec39887fd208e1d6a54ac53b112f14040e389d70a9627721b3c6570cba1cc43608c2103a60d9c80840098cd60022097c4fd025d1ff636086f10ec302dc5d9876109a634dc707476193e2071452b46158b7a2a0c85a45f587b227ea204c15f08121d8431082fe8afb185430c82fa8a031404549854d15c114062a88545152913fe5118a35055a) (ReplayFast.packedGroup 6 0x854065405180a2390c2238e34806300ac21880050e5e1b4402c803d0062298449b8215014100c6015805900721b44361803d04da004c00a80050e5e01ac01889368143382c21a8e0480d7197432086b70da21b0c002872f11da12dc38c82a1096217fc298836106b20f448388dcb0406365202cc4310da20014397802d014100ae32e864108621cbc015806b01161b44396800500b20286050812d14c21134098cddf04123812096c44d1c69028636880050e5e346c679820914c2338a045c08b1a1a111c690408b88a6113471d406b8862197439786410e5a0014015805900d6114c045865d081a001439784e104423842045c0050e5e1b447218c910ad6083c6f2406b8cba3eb42068599000a1cbc5958d1b0ad6338c03586d10d8a1c4c0b180798406334a035c72f165615ac6718005041233ca02cc431005a0f8c7d6840d0a06121421d84431a5e34842ac843d0da21adc65b8d2b19e634b412386090cc619d44378889042a334c0e6828d03ce0b541c786fb04de1b7c5de402d886a110c686402b800a1cbc015802d00a21b4421a8c6d18d6381410a82091b4a04b46ef4051882610ec60c403184062c2a016c02b000a1cbc01687af086238d42238c190da23604705806504123782016c02b0e5a1cbc3d78e351c9634ec30684470a0a00cc60c86d10d861adc7058e471c92211424683f910e100ae218802b006219742068fad000a1cbc3d7888d010e37840168aab04060142016c0050e5e166433f820304120144705828d0da200b2018c43100560014397803080af080c6e5405197ce2f942b98daa80631ebc4468de1040608246d581631c1500ae21880050e5e00ac2ac843b1922323c01880cb09c6058c6f282091c2100c62ac8050805710c421d802b0e5e323c648800500a2032c27180311bc90146101888d1bc900c632e840d1f5a1664002872f010e08241018e1101961b14146802d895615d4565402b8cba138420640058e5a1cbc6278c4d00560014218802d006233f42b98e1f0876388436883d5169e1adc6ff8e2b1bb238b47a78daf00c6354c02c8d728063313c22984431c42387c368856b1bfe082c6ec402d886238bc024804b007e357c17f8d9f19fa05b417484431c3e07c40bf89d0800b1cbc627802b189a001467e85731c3e19743968e2f08ce059401f888d1bb218f40168d73170a3d0a016c02b0e5e00140188cfc800b1cbc02b8d7302ce01440028d39005a01e439780571ae6022c70f852900a214b2002c72f00ae35cc0458e1f0a5201440b3802b00d6354c20b881b103a20847b583030f3a01e40018005018e04c40508275060a3f546ec406b8e5e00ac6268c4f0c8202846ec81f700d609146ff82171b3d02861028d9f0416058c6ff408b8e5e313c015872d00ea015c6b9816708b205c42b58dd908fa1214028865d063e38840998293096e34e47158d53005a022c03c879b0f3e028412386d11bfd0c7e39786410e5a1974015805708b201d46b9816702e211f426884d5090a3eb46268c4f063e128c24b8e2b0a2a14d4217806d097e354c71686370cc60a0c5e1868c863f00ac32e84590e5e1cb403a80571ae6059c0b88fad0c8211f426a85110b3201446268c4f1a721c4c016831f00f214d43cc842f152e01b425f8d53083638b226ac0751ae6059c0bf89d682e338bc024804b05fe05fc6af8d9f05d22a2a0b2c5030a123eb40248d5e80af00ac39780571c3e11640f8405780561cb43978e2f0cba0c9c6ec80570a0614246af804908223eb424284631c42171c26a40578e5e0c9c6ec80571b6a20f202bc72f064e3764015872f02ca015402b416384be180202bc1710ab6171c71085591a7200b403c403582ce14a42ab402b8e5e38743968e2f005633f45a388150f3a00bc61280351ae6059c0288078806b1cbc70e872d1c5e00ac67e8b4710163bf46128661006900de31d852e806b07c470f83270f0e3762015cc250e5e1cb458b8e1d1c5e015c6ff802b0da23882015c60d02c614944768e1f0a5235cc1938dd90aaa206475383f11e0e00d424380371abe38ac0158d9e8aab23b43c38e1e82c7058c2e3855482c7183441f8ea707e23c1c2438489006e38ac69c82671b3d015e39785c51c42171c397872d162e38bc70e860d184a171471080571a7212245eb83f080af1cbc2e28e21184a1cb470e803900ae38ac71782671b3e00dc1008dd9064e35cc2e381630fed015e39785c51c4230943968e2f1c3a183458b848707e2203c408886d111221a433a85e30df60b5402b828d1b3d015e397872d162e38bc70e860d184a1714710848707e2203c43688690cea177c4058efd0c8208046ec83271eda35cc3938057165121a611c82431556367a2e2cc250e5a1cbc7178e1d0c1a11a436186b71c5638b443485c51a7121a6246803310d221122e2c0390b8a36bc70f8d530f6e402c59d4c258e5e3874320844d088e10d467e8e211c3e23b439384b51c5a12dc6a986d11bfe09ec2e28f6d0d86138469c82a11c5612345164c199c7610d47214b8582ba021a59fcdfb0a0a37c2594c8ed1c3d2c5e7ab8e2e9617378421a8dde958f12341248ac6824304847db43f99d8a0fe256fcdaf099d2a662cc8518952b00ec4464a919c5636f41018dec94c33c5442947f78a0a1fda515cb3f111924de6d584351b49243e3bd903c91e7)) (q (ReplayFast.packedGroup 6 0x15a4311866716f640b45c684ad02d22d02096c62f02ce104c018846f02e215ec2b482270422088c5418b0d1602105c365812d0c46199c5bd902d15ea12b457881698a0e1234572412d961a2c8c282855715f20c9c39c403182ce05c401e80310c46199c1f981e705aa04b40fd860702d22e34108822317062e243658bd904be2e745d08b31163e00cc34441fb82e2059c01e80310cce0fcc16a812d0c5e30d422c821104462fcc6098bd918c62c7c4308efd0cda2edc193831f18cd05a60b88167007a00c433383f305aa04b43178812825b40b462d8b99187e141c0038c9b0e5604b2003c16f0a4e001c3c6412d987e0d742b883650ad232741e985d10b920f24571403182ce05c41ae856906d615dc28c812d18b632642828c3f00622eec0b482fd17320b9c51f416980c605dc84b4031987e1414306841306ba15c41b28577024614a42ab81690a7a18f431a803117fa325c1a08bd9079e2b82096c12d02e218bc2ac866d178200f462482110446301c61583270d962f64651888f03f632b22acc171103e219c62482110446301c61586cb17b2328c58f8cac825b04b42ad855902e218bc336881f10ce15dc2098571024614f43a083650e7e0dac19487290c8e15ac108820d188e303c58f86cb188515ae5f78bf30a0a155a2acc12d0aee15a428c803d06ba0dac2ac856b00c615cc5f7822317d601fc0bb82fd1cba2e0c0f182e704be2a9c0c98b388ae7018c01e857b06ba15a41b58211041a30d460786cb188601fc0bb82fd171a39740f1825f095a2d042468193155915ae5d6821117691566282841a825b04b42ac855b82ce1ce20fdc12d007a05c41ae836b163e1edc331886310d6156c0bb82fd03d2078c2f3823904be07ec33a8b2d091a2db22adc36506d60cb45ae82911755156631781710c9e0c9c2ac866d176a088c5d88bd903f62efc3db8b5c8ab318bc0b88f7e88b330d462f822308b1155e0b48f428aab193c29cc20f17f914d6096862f1efd14564318b1e88372fcc1088c34882f2c743658b0482e7310c1138b1c82cf105c0b386190e861d040e6865b0bfe15c420985770e1214ec29388fc82cf1b4420b81730c3205c43a18741039a196c2ff8015051a059c60982211869059e16a807508361cb40b3832720021446110820b17dd059e0b3822118562ec40ba860d0a0a00c20b3cc49176a183428281670061106e61682211895105e32b861902e21d0c3a081cd11d617fa0b9c6c3082e05cc58e4417882615ec2b884690d6e36642674173961a182c0b98417164e1cbc20d441796462c3430c841302e21d0c3a085710ad215dc0e687090a3214ec282852715d626e432d85fe82e72c340b8866715ea1cb45848b270a4e2ada0b8c5150a2204cc3208645039210c43c48171082e15c41b2836b0aee14b4088832b0a7614d40b98443164d05ce2218b091602149c0b9830f151d14d65888bf5041e30da298c57b0ad2129c13384a48a5b15a42bb8afa8a2b14540b884171632110c6394515882e05c422a8441162114460b8841704d912fe17a895b13bd10be85689df14ba06ec50641e19fee277c52e81c113ed05c620b803d03c20a340e4842f02e231ca217c1e1039200f414684bf00ca10bc21a84e318b510be20b81e1039200f414681e90c3e078c1b284bf00c215c403181b30af615a412f84ad0a2210dc64a8b75177610bc5a8451182e2316a0f0c4bf00c215c420b857b03c2131a284c4a302bd138e5f9820d1825078625f80610ae2007420b87430af61d040e681e109c631cc30c85090bfd138e25f841700ca2fd410884e283c311040f044e3882e09120f0c4bf00c2105c0f086bf0ae215ec26741e1897e01842b88065082e15ec0f084e30a1318fc26744e3983e2ff426ac209187d07861b2836f097e0184032829d003a1d0c3a081cd0bfe18640f08c1f1cc241c225fc03d0862020a25bc451087631ca21ec43d088e10d4637443d98a610ec62b44178862105c739843c896310340e6862501b22ff41058c1e894715ec2b4835b02c612aa20bc455081a105c62d81cd0c4a125e06c847d97fa083c61f44598d96304a21ec1cd082e2c3431280d91602103458c8211161110ce580820d1609105e2258416885f12343d9441ba0b62caa20bc40d086211347398b18881b073430c830487f300bc74040d98e861d041f280d8863f149c77f43058e861d041f286428607010c12f8f3885ff084460042a1891a0fd2149c4b5164109b61368b0d0886314a136c435089a2c42122c441186d08d67c28a0d14ba06dc4fb41f78e4614ea0b8c4410896314a0b2cbf900be31ba099c7430e8207341f186250bfd04c63048505090e0fc2096c6070c0a3192050c76b1f05022e3bd8fa280f30e340cd40018866121c3058f1700020fd2035c3d70b1101662d983b107ad012623d8b7c80633d0c29485e10aae1bec443883e805b018c01d8522805700b40968d1a801b10c432e872d0c821cbc0158015001a004c0188049007e01ac5308ee30cbe01645b286c30d6e08d4207853105b21bc2035c72f000a00ac018803f0096014202cc0590886114c72140599a4210ec68d40519f3e083c03c40318056004c00a865d0c8210c4002872f0062022c01e805111da298438c853516c2041474685ff00b21b140438539216e2cbc15e405980b2111c09840599c22) (ReplayFast.packedGroup 6 0x4c2150cea702d10a4e341866b09a21b5a0d8c04f007a00c4341866b09a2079c0d8825f0dad06c601e81e70472180c018817103622d142458b1f204e3e920d8c03d03ce08e43158603006205c42438fa510d605a64318e5a809f00f401886630cd605c462d860b090e013c60f816903ce2dec11c82a116a105a63118c990062316c24386830cd6134429885690aee146436a85050ef2031e2e38aec809f1a0c01884d105521b5a018c0010062031c0278169063e31ca0b4c40d162211a435b83c718f1013e06380310002013c6398001186e1b441108c1682cf30dc322820f17e9013e063840d18b6059c61f820f17fa1034439829116ea013c0e680d90c46326461f802f02e205d438a4167818e00c42068c1f041605a45fe40c7818e00c40b38001036231e461b8223082d06c60d8829282cf059c1b644178d7e305a1b6c0010891059e0638031096a089c62340c78062194c1b68417150600c41b68459082e18ac063816708be3a9c246822703fb30d462481fd0cce2e32246c031018e0db422c862b082e059c22f8ea7044e2d1c61a445f8c56198c43b8213044e117c5f74167818e180c0b88ead161a031c301866b02e23a9c0b38af116f6188c82d86d31655117e7d4887288b3105c0008b110893089c61b4417818e00040b881b118a6305c58f88631d4e07f45c8866718f61d143698c7e87a33a9c28a43c7807a1a0c2bd857115bd0db6018836d03620aa43298a8286db00041b640c78002031c63b86cb182e1b0c639836d844630da193c20d17e908961128c16818f073420680c7192a187c36580d9183e2ff4105831f83622c62063c0c70d9606c40b940c786de0d94063831f17d6084c0d88416863f08341128b010363117c739416986de0d94063cec110e500c600081cd0a6231bc2068c830062321c30f826101b2306c1068bf8806300c462b800118de1034641860702e230ec0638c89163e218c7538167169a097c096c2231835031e61d800118de10340638c8280630004637840d190614c40b88031169a016c6438c570c0e059c753886318762c7c64480c78446089c1088c1b162a2f645fc405b8e8617ba018c00118de1034641853102d1000e3038da306da3a9c2f08eac800300c429880010006320c02d80c7025a2d340b4c04303ce3d6c1ae836b1876412c1138223162a306c0b48158825b00c4298812d0002000c641841300b6321c30381710af615c40b38ea710c630ec1088bf9163e07ec644405b84c2016a063c239025a00c400080031906181c0b88c87018e322433181b1169a1234150cc4502cd06c60008031000606c464140c7800200c40018c83018e2d340d8c25f00b7016c60d40c7800200c46438239025a000c6418607082605c42bd8571006612340b3880f03f61e845fc8213162a0c9c5cf8b7080b7088c61d40038062104c30a8001006218640b887430e820d741b281cd0c7e17fc35c86b51836324461d83d1078e19844c94001825a00c429881710e861d040e685590002186431f84490bfe005409281e90d5a0dbc1ae86b904de000c243846e80071ae400a85691846116414d8c0104162c744248e771e5100060968001090e12240018c9504ce2d42001c0030b8a1562001c12d0002121c24480310a6205c41308c9516aa2dec181862316f214d415040018ab200c429884d50002099c1308b510ae60c7c59640018ab204b4018841302e215ac35e85d7192a307c0008b7505362ff4105832716310006305805b09ae06c4416882b000621ac7538efd152e000406385df055619d22ebc5590ad61af42e2c4d50062104c2bd8571098e0c7e01884130536171402185d717d6089418f8b008baf010c01884130426083418f8b048b8b2cf41068b388ad713542ac80310a62104c2bd85710dba07ec2b585730b8a0c0c59c8213064e2bc22e2cb6304222da22b9c4130af615c457b456b882615ec2b88b510086097c79c84c689ab15640968031082605c42bd857109aa07ec2b58c9517fa182c2ee81668ad704b40b8857289ab04b42b58559006214c40b882610ae6307c26a8b7505362ff22b9c62f0c0e25a22b5c05b16a5156e2bd857103f511be33089a887e7097c0ac81e31cee02da096c03108260fcc62d846f025a317a237c46f0ab3104c018861488df11bc33583f318b618643a1836f0e820d740e6863f0bfe00540f385590d7209ba2acc3f318b618640e687410e8618fc2ff801503d2079c14d8bf3089200c4298836f0ad22dec609820b161a425c73b8b9688df00c422cc4130af63d021f9c0310a6205c431783f316da0a8440f88670832304c1308e5b18bd09863a1861f04c21a0220cc22318690fce329803108260c9c586821317e60a6c30a4327807a0c7e03088948543016c38841fb8536131a0bfc63f0c2905b63e8861482b3097c0ac4169821202da0b3c033054104b63568614806b121c2448b9d04ce2cc2018c167082605c4018846f025a316c58c8055006a199c8168b99083205b4283817f0f1a30fc64d820f064e2ff201ac167025a316c0188b1902e232642828b471016204477e8ec30f5200d464d8bbb064e11f2096c62f006205c40968b0d042608945f98c130d7e1b2c6318c5f163e218477e87a90cda319c1938bb6825b04b43178167082600c42378a8316121b2c0b981690bae31220b4c1710af6))))) (q (q (q (ReplayFast.packedGroup 6 0xb540b8816306b62d346438b1f10c61eb40c980f4805f00cc0018c3b000204cc0e482d502e2322c3028031191200f458f8223005e321a01ec0030066000409981c905aa322c3028c3b10c6221c37d86e1191a193c1088bf880631924325864718de05940188c8c806b00cc02d8000806700040e480330c4a012c80d4033800200cc02586251d9100ce000813303920b540b88503006a1194231845700662c2461f8c49186e181402a8031009e312a019c001006a118c23281330066193c01e822700e500f600081330c9e14e458c4033800200d42318032806b00040e4835d06d60bf40888133010e00f401a80611da6021c11380010266193c039c211160101861ae836b05fa0444043803516123b4c027c64f04262fba01ec00103920d741b582fd022207740438503026618a40b8840d0c7e1904322803d161230dc6218c4718962fbc1ee86630f52072c40c8c490c121b84445403d86d60d943208645065600f42b885770a762c045938b11061e149c56e403d8c8a19040b3820f00aa30240ba878c806b30fc58c85551da500be1ad8c1a8007000409980030c9a13440274003805e000c329800100673b4c0e4402f805e1344000862507c61d0c3a0854302da000426880530946000c0198c0f04222faa019c20d04462fba018c6e11f0e3c9437d4003805e00040188467000632541ad8c1f00ea134431283e30e861d0461f820902da2ff2018c02f00ea00040e4804b0f1213442bd85710a5a04447858084805f00c40008625039a00cc0178b11081a0182019c0310006000431281cd06b631dc621840d01b20bfc64a403180060004099803106b62c746218173041e32543228c008063104c268874300020f8c3a0862502da400400081330062144420984d102fe2c62018c653006610ca001c4d1000204cc312857b0ae20734018803d00e6000c58c8b0500c21314325803480c32c1458c80d90069000e00086010cd60dbc1ae803d04de13440018075000204cc0e4804b07c615ec2b8836b0aee073426386a900c2023406d807f1d9a42d40ff80e68007000c03ac00108b639ca039c00109a2016e02d8132807b13440008133007a016e206817e807b13442b885690b9e00f400081c902c613442518053093a1424099835d0ae20d941b584711cce3b4c3928723212e055c03081b3097d013e3238614807b000426884a300a6072431283e30e8615ec1b885710ad207343758ed2806301d4017c4d1000204cc017803d0962013c2388030807b00042688509005e04cc31281cd007a1034027c63f000500f603a849708e100be03a84d10ca600bc018c0010a122a0a017c65300ea13440008133084211c2001c4d10c29000601884d1000200bc4398073027600042068003006701d4541402f80021034001847d0006084c1138bee8003000c01884d10a6200040178c73006631dc130822480670004629802f18e600c4268800302e215ec2b883f91d4e084c4318bf503f62c7c63c402f80060004629802f00ea00c4268853102e21d0c3a081cd0c3200cc63b860b090e0fd4407886d007a08e47d28c790c7e17fc23689a8807b000400186190e861d040e68125002a059c2ff400380621344298800102e207340018619081a314c0198c77090e18543a187410c7e11bc2ff40338002103462986190062134429881710e861d0439f81cd04ce1ab45a486c118f2122463f846f0bfe190432c895918f9000e018800102e2000c6298b1118e600cc63b8487007a269c5a4403d809e00f401884d10a6215a41f9404f800231cc60b83270062134430a803109a2156a019c00118a6181c01884d10a6205c4133826100b62d2460b82390066122444e880f1d4e1e844318b9f16de0c9c14d8c790c561952001c03109a214c40e6804f018e000c58e861f04c203642194035841a2c02001c1310506000c61182231885000e09881b1050607f45aa81cd0e821d0c1f28c9f0c9217fc3118ca30c0e019c01e803109a214c40b8887902b2097c60081e3016e05a416a8109000600d20fec13103620a0c64f860700622274753886302e2195431881fd18010a0e1f2803109a214c43a18741039a187c13080d90bfe1924613820d180906c61f287430e82073462f8c630c3e19242ff41318062134429881cd0262317c30f826101b2138a098c1710c5600c43038e910ca9031e02783e500621344298874306de1d041b281cd192a316c133861f04c22d4406c85ff183e12245fe8649192e0a7c13c8a2c809f0f9401884d10a621d0c3a085690aee073402781310362316c64b84870c9217fc3118c990a32141426885710ad2173c06341b18362318c20d8bd90832304a09dc879052204ea0fec6a110e506c601884870062134429885710ad2173c2e38a6e82d318c410881711d3a05c41f8850503f904c6027803102e22c645908b0d090e04c472d87a310c904c658c8631160201cc43c8a82809f00c40b8804f16322c343158131160a05a457882a1113905a6018868309a214c4181813a8263013c1548a82809f013c31580310cc613442988171052604c458f886110ca21d4411816916da0c0c5a2848b09ad05a63468275050621cc5f9413182e200c40d886230526013c315816902e200c409884870c0600f4268853106d621ac7538fa5113a08e45ac81e302b2017405b413187a2) (q (ReplayFast.packedGroup 6 0xae3bd8f77120a00546b08164804f089c10e8cd2803b220400e8215043208046e8401d82e2080c8174015802a00740138fef097239b2013c015165e036c2f885fb0e5200ac47580238ef6198439d401581b63ddc48281690046058c7bb890502d22ccc46985eb0bf61c1c00a81e711ee236c0eb86f90ef636fa011c015004604c200ec02707c600741f2804f20ce217a027c04f02b200742f585fb07c60fa42ce86c71cee06c20acc01d1eee241401383e510960592027c02b009e007208ec38d1ca1013e01383e51096162200ecf77120a07a408e81e907ca007400a83e3009e0d9c7208e39010623ac21c8d1e809f05640f4801d002a013c0e541598cd6009c0ac877b0db1056600a85eb03ce032c00e81e901063ddc48280db03ba00ac0ac41e9804e17dc2f586810ef630420eec2b90d9e3b6469082051bc9072e4d4867312cd05b61b7816c8393000413441b39afe36241058cca82e337041038df4804f009c050cf771209009e01383e507c60fa4472813b038e071446088c70d8e02844d94027805623ac01383e507c611ac0b886b5011106c6383890e82eb1dec001417187ca0f8c35c846a804f05c4013813b025a2f6a013c171004e23940e288c7116e26ca0b8c6bf0d760222018cd951b7208346c340278d7e1aec013808911c9009e01380db1215009e01381710d06168c1cf8757038a22c445088c70236236c53488f6804f05c401880db0d0605d40e38921125a160c2d1839f0eae24541c083e3116222845348749124a1bcc013851e82eb1afc35d85c102ca239474d807282e3036c0b1403181b600c40b1c767121505663b389ac8063058c1f383e3006205642ce84e1217a129c35786b31c22393c10c8267019500c646380310d761afc0b8403182c6007400a80310d6a05d4218804f8106013a0bac0310d7a1ad40b188c702ea07140b184850bd600540d880cb03d205a4818816e83630f8c0d88e370432380a0d8c3e50c1e10fc4078ea70fc6218c0d882190caa18bc70341b19c9a3834121821704020acc68e8ef11bc500c60b181751fe6158c1f184a90bd60f941f380310d72393c0fd8b7b109a3792018c16307ca390c46383e31c7606c42188439006234820d8c1631c2207140ba8e5307c638ec25484850bd600540d880cb03ce09940b4902302dd06c61218217087e0804690880f1bca1f8c3d28275056505d62f580150cfe1abc35886b30d5a3844727821903ce032a0b1c3e707c613440b190bd0952005401180b1118e05a40b7817385760e2c77241638b9605d40b9867f0cd6036c34181b10b3a242c0d988b1114216143a58381070a258449e8e7702c506ce2d186831f921d5c1d486a1127d06c649c8931125e16141c2817fa1423f220bac1730d661abc33f866b01b605d474d817f0ece1db44d2417f8cd619fc0b981750d5e1acc74d81b10b0a05fc3a541b189a20f8c1f3866b0cfe05cc0ba859d094e026435786b31d36036c44f88a7115a1f5c0d88975134a3f5c3ae897c83631a0c2d18757073e0ea4350897882ff0df41c2896482eb036c34189391262168c3b38585070a1a843a58935113e0ea47ae41738d661abc0b8c08902df0714472416d800209aa09dc13b11c905a646381b91199059e1c683ce82cb23340b1c1bd118105861d98160809f0f941f1804f0fa610dc2228d0082c31dcc7d740db8ede036a027c3e507c638c40278e3e82b30f9c1f186b70d5a42f206dc5bb01b5055e3b68efa827706fc46640db94920f9400e83e700461a74267896d01b504ce1df82a482633cdc05a8fa0825f1c145bb411b8216046a096c3e507d20282092cf930779046e1f183e9213103d61df8fea81c3364c6c2820b19a103661be8f8e818f0e047418a68814316e48594075875a0ca2039c8c7120a070c46040618b46028202dc7070e7901562d9804b8b2e1742019c5631cb900ae01584310063007400a8082804f009c00a83e307d2018408f402b8056113422183e307ca00cc5b9803104da007400a86d11c02082c10b8ddb06623682019c44308aa1134719402b806200ac36683e507c6015421a84411a0500ae025805b0056271c019869d13820f94013801d07c602ec76e8955131e056c0958cc5086a330a015c3e507c600ac0188073086a110468186c30d6e341468387450ea234243968d0a80e70f941f18cff0896344436186b71a2634543a287511a2e1cb468c405b87ca0f8c0158767121601cc018804b0be217ac00e80150066016c03a873d0e761c1439081e90cbe331a03ac6d1011101ce1f283e300561d9c3b689a50066152c4ce40618a32166c08d405b825e27042a389ba806716dc019405599fe112c688404b89ce00c601883e507c6012a027c44f2019012e0258cff08763402025c447086a343a018c44d006100f615b8160806b0e24045403387ca0fa43c0403187ca0f8c22984431c6100be3308082800f00e45fb4003871a3e8a000c001000600cc61d80070a06014c2518c1b006a088c64140078066000c61d8001026618a40e482d502e215c41b2836b0aee00bc641840d0c8219146378c8d0a760cac0b285570f1a001c5dc8175172a038458a402f8066000c61d8001026605c40178667172a05bc0188c890c92192c3238c6f02ca1e346464031800600cc61d812d000600cc61d802f0cce2e540b780010392) (ReplayFast.packedGroup 6 0x335a004c3af056a00221f1c3e313020cec4bf441b919224040df88e088331d9c5874417839e074c55244138eea25b218ac77909bd0b9e45e81c712010b8e160907682af16140ab427b83161cfc1df8e8684f309e413d82e31add09ee18a82e71b8109e66fe82e71ae1015e0e781cd1b2a015c6ff40738d0601cc13d82791a9110360f7831687eb13a45d343f187ea3322070c0e107e2371c1028cee8063073c0e6803087f31cbc19543f5841e35f21f9cce5040a3702004c1d103a60e2c165800906e50fc610b820119c101563bc805487d3048c07843e78eca1da44b6890687ab0f0c3b2876907aa0c0c4834075839e074c03a43e589de14321f1c337068226221eac8e1036e230a1e8c1450c710f3e29d853d0e12048c7ba43c7802600840588f1901690ef60c483ad071a3a1a1b7c2a320a607c21b6c00106de05b413486af03b90da62da841f0931057e097815f1ded0d9e2c587ce86b7165c7ce4331855a3c0a02cc38d0b2e329402c8e5c864f16f418fce652012079a00fc4fd029214fa00cc01f0032099202cc05900822d0a188c2df20f90c3e20f80c8861b08b405180d11f890c1628e891f0a310c0e2cb8fb885ff1a9c351813085cf0c441868dc885c735c41878d6a856701f403d8028808302340208014854339941aa81a085271c8458342918cca192409842838dce3b6c3834015802a22ea137c01511e509b600a90ba84cf00542cf4265802a1d6a082c0150209098600a869e84bf005485a424f802a428a124c0150df9051e00a8146848f005481241ff802a07fa122c0152101090e00a90848483005480c4225802a2d9a110c0151085087e00a8890842b00545b0420d802a14da105c0151dbd082600a8ef883fb005434741fb802a324a0f8c015185d07a600a849e83cf005459241dd802a13220e5c0150cf106c600a869482ef00545b24171802a3fd20b7c0151d6d05a600a867682cb005475c4159802a108a09dc0151e4504c600a85fe80530054014406b8b6e22ba016c131027600b4035857106ca087410c821f181e2c2403280870b1225ac7368ed080d700045e7857106ca05645e4806b0b1225ac113829115fa3ba47368baa82b300041118bce826300b409d8131000211040b28455026200040ac821d15f904c612281590261059610e8bd482b3214c7d98087028a28aa09dc0b9005904c622a8b08825b3a3c58940b9800204b405c8bce825b000410e8211178902e610e820717dd00b609681590d9e0564016812d01721cc42b485770276185c28c8131185606c45828c130a0a113456a4131800204c4584821515f904ee000813b039e05a40b2813115f905a60e79000827700543a087430cae17fa098c001042e08845e740b980020d741b58062805b0564096800106ba0dac01680638e620bea016c12d02b205a403187310ad215dc0168617007e3eb4291851c805b00541ae8741027600043a1836f0af615a436086cd0cba195c13584a502e200b42ff81311cba008405c4169825a1cbc0bb413b8e6205bc01d872f02761cc41b2857106d615dc196853f11da05a42bb85710a7e0dac1b2832d03620d741e7800103ba072c5d48bc5199a0f142ec8ad883bb15dc2b8853f06d60d941968bb517de312c18a852b149d072e2bb85710a7e0b945e08c07195e0f14186852b15b106c60008c0f17920b9461541778aee15c429f88ed0af61ad436684c482df00040b78bcf17c60b9c5c04171958a2574182843c82df2e8c17282e9171904c6000813117922cf41248c2282d319147b64165842a08045f7415980022f7461f815904362c620acc08702b2320c0008bdd187e0d742b883650ad20dac0b2817705f22e6472e85cf05c6171c56b8aa9096e064c0f88b51193641945fe832b061e2b420b2c3650ae201ac0ac8c8300022f7461f835d0ad20dac0b28c5b0b9e05f42e3851705f632641728a4282cb111c641415980020d741b5816500ce05a40ac900f05f105a6033800117ba30fc1718fb7173105661ae85690aee205c0bb8b991cba056462d851b0a0e28fa0b2cc7300022f7461f835d0ad20dac2bb816502ee0be45cc8e5d05c6056462d851b086a141c56a4159973200045ee836f06ba00fc1ea8159192a126c5a8827103260924550416598e600045ee8c3f06ba15c41b2836b0aee2eec29e817d00d614a401d8435111a316c1948bfd0a2e0c3417d8c9905ca2b3a0b1d0af100905662b4857717a504c6000815902622f820acc24304822d52098c247166904b60008be7189e04b410d8b2a825b313c0008be7025a0854618412d825a313c0008be706de15ec1ae856906d604c47f38203174a0be460582e320ca01943628b5b10a232ac13884ad158e31b209dc0630a4504b60008fe70276313c0008be7025a080c605412da0ca1b14096413b992204ec2238c6c8277324409d803f08761ebc63f413b88a23272098c00117ce313c10d820316562a54605412d995632440008be706de15ec1ae856909562d6c138848b04922b22071c0e301ca0d5472e411b870e027474940dd83ae093a06dc01506d20372050c0a1037206fc55140a1953a071455740159eee241408d80db002a04ec050812d1365046e00a8f77120a05bc46340db82360286050801517b501ce6a7908d1c3100ae1d88f0c802b39d401580151eee01ca027c76707b1))) (q (q (ReplayFast.packedGroup 6 0x106004804083fb002415941fb80120a420f8c00905fd07a6004831e80b3002402c4015801200520f3c00904dd074e0048266820b002408241d18012097a0e7c009049d07360048248828f00240a341cb8012091a0d9c00903fd06c60048244835f00241214177801209020b8c009044905be004822082d3002410f4165801208520acc009041904c6004820a81c3002421940b1801207f2042c00903f5020e00481f080e700240f440638012079a02fc0090395015e00481b0806300240bb402f801205c2014c00902dd00960048168804300240b2401d8012056200dc0090261004e0148009806200bc01081cf03a6006c195800900262174058401b805e3ddc0048013046e02c41db81ae802700840e781cd003a00943988031005e004c00d81b31b1237046fe808508ce118459f84311be2080c1fb805f1f023e1a018c021039e073400e872f004900260128765001100be012876503a2015c01081cf039a0074009801b00621cc401781b31b1237046fd87af1e9e020c1018df10862017c28283f710163bf47c3872f1bf900be017835503a20f0c01081cf039a007401281d3047100c601781d1071e00c2017c021039e073400e80250e62074403183c30026006c46b802f0042073c0e681b301c20b9403983f080c700840e781cd003a00940e9806284730fe41f14237804221720e8c02110ba2382039c0250eca015c470403183a201ca004c009047200c210cc3f50aea3aca103c19b033a0d5403fc56307ad015e15880088063008442e88e10562233a012c0210112238401282b107960022012c02100ae09647ee80250036081c018815b0042073c0e68057003a086411b81b307c62fb47bb8e9f00fd08de012801b040e00c40ad8021039e073400e805711da080c11b83c911c108de0108d6f0a5217244a7899907aa26fa058c0b1046e2622018c0310042015c12ccf7700fd081e01080571eee081a101c021039e07346c58dc3040637ca11bc33f1235086601081cf0e5a0cbc13c89891eee1db44c642178e3e2e6a102c3a91cd506be10281ae840f25b403f4031877200c2102c20512a606bc11b81bb125100c63908030840b08dc17b41af928a08dc4cf405180a237646cf820519f9064e1018de882c7389c6ec82071b3d052e3398f5307b1046e0b183cc81730e141ec86731c7902c619d8347122d01fe10b89c480ef164c2d9861d0da6173a03ac8a511561fa43cb8f888043073c00981d3039a00840a582b9057623544678077118602c405c88d703ae01fc46e83ad00ea0cac3bd8f770e42240448387671a6a367c0c98051087a357205cc14b0ef6052c15d88cf0712074c0e682fb0de601dc46182f901d2046c47782b911aa17e42f985ed039e17f41e983ad07660ec446e89071192350c0f780b91a9237640d38051087a35b205cc7671f76240203bc14b0576233c15c88d500ee235c0eb838d039e01fc46e83bd075a02e41e986cf087101fe0e781cd03de0cdc6bf4077871a073c009801b039a00840e8807f117a099466387310cc22b3447388dd00ee3e420a5c2a9029606bc46a41d1872204241e38fa0835f23841be81af07760f9c579890705960e7c20b8feb11ba23e419d8806829723840a583e7035d052e0a581af9eee106a0a5c2a911c2086413a82bd1cbe23bc2c68393031217e42f985ed039e17f40e981af02961b14368866108aa00b41368259076e23740f78ded1bca121c6ef414b84f6241c0e8827706820cec21f88d70296237213bc39b06fa3c0c06c88030de622b4788890100c21c2439941af843209d415e839304f6397c477858d0552074400d81cd0d9e315422c88dd076e06bc09e877904ed116648388e107360df419d8f0301b2200c37988ad0ef2240403087090e7111560e881cd072609c21f9c66b0f99085e3b68767134106ce0e781cd0366085c1f9432584920c92023c601008e147a229c4f50b6a10a40fb43258b36059473140719f6601c2130c7790b59077e0ef826086470c941918372806700cc1eb44518ffe1b8a227c71b05a20cb2226c4f70091112e0c485b709ea128404f400d8e6e003439e4449856e3a12223c0e9032911163b78d330e421a4434b82490e6d085e154821687eb16641fa411b8b1e046a221c389204511060c58b5688430ce444b429b8536108221fc0011fcd10f601d8512803f16e400f40198022006221dc5ab0dd90a4e3b8829282db0d740b6443980022f7221bc00117cd0b7e1bf82de85330e0c14c44358742125213fc3a104fd0d361a68fc68867062c3a9428587420a12211cbaf1f1508961da822484cf0e4413344218c961732082c21502090c6e1d1831a8413074c10441e98ede07a21b6c5b520bd0b9e1d98773054904be1168b8a81673bdc300812e8063074c0e7832a801300c446781cf03a20aa4004835507160e4c7a580b2843301cc470400980260094154821911aa00246d9421984322352165cf7704ef0b9c4704219855207447bb8ebd083500261d7836d001102ce4998977038a3ddc4bd40318062233a039c8c3038a3ddc480403180620abc470403183a20734154838b059609a433f82a904ea073c009802101661dec74d907b00e61ab40184073855201cc6ab82771bdd0806160908e8063073c01882011b96081c70a4201840208646f44217839e07340d98201042e) (ReplayFast.packedGroup 6 0x237a01bc709006d096613d82f9008a09ec0dc8bcd1195090e3918719003505a60b28168806f01142c8818507c20f741ef8036801716640054197883e11ec26e8ffa822b05040394041832e04541f8804100c601b412140459eee011448141fd8e0a300a022c045118902562158073814a02ac009405388560322022c095008a014c03981fd0aa215344de82e7136d07f6495892305ce1514493407380a601cc495891d1246151449382e50e3e1dbc573418f866a031a039c55107a9014e2e48073071a0f6c1ee85c700a624ac1738773124e3584566854b0b12244448c8155025635d46bb84571af1014e2a9854d037a014c4a882e712ad014e17b805280e722fc2a9854d038e06f44c8899b0122251a029c9ab0122270a022c0950b0a0f841ef85c300a6227c3fd804511ea151447d828301ea2422022c095008a05740cf8fdf121223c41ae844b11f6152c1fc4053808a17242c280531666067c08583750e921bcc18c8073132a266c5b5854b132101ce029810b0b0a17240cf83750e921bcc28f8319008a06fc4788b6b080a0c9447d4053808a17240fe81bf00a63cdc47a8a69130e1514534898501ea2502029c9b5129626bc07a8545136101162e385c90b8616141ed83e107be12140c783f70cd6100c1f380450ff6209424880991fbe3e8402984010ede106c2a28a69130a257c15283931d4501161f385c30b92171c201858507ee19ac0c78485030e102c20b8425030e102c02985c900e6011405184110c2e096417f894c84b316142e4834b0e921bcc2a28a691fca096220bc96f12e624ec2a280f512e10f9e2e185c90b8e100c2c283db07c20f7c1f380990922209441387fb0f061d243798ea9030e105c212c9bd12ae151453489c3068e261a1f3c5c30b92171c2018fa107ce106e7ef88f4880716141fb866b031e12141ed83e107be227c45387fb104e124404c8fdf1f4210040398402882f0f6c201c76f18d101ce7ef805300e510064de8987080225ca039cfa1030e1614201807312762504200c3931f6a1002039c545077e3fac4c2876f00e61be43108cb088073f7c4b7894d072609c4131819b045e041c0d9440187b60f8437c8a691e12143212cc9850e3e1dbc39941fd84b207f407a84010b4a0b9c4a3440181ea16dc2c283db07c20f7c1738997132a251c2ce8e5f1e6e061c4b189830ff61c7c1c286f9106a227c286874901d21d948538e5c83fb09644da89a3137a16742af8ea10a9e36a405289ab01f607f4770801284b309640b089c30a8a26f2192c54b135601cc4a44095812a23ec20084030ece171c478818f064a102e75d88d08807153445f421f89d2087a200c8fb0a9615341fcc325117e23a41fd8b33033e157c7ef86c711c60d54052856d09f206fc009900911950fde1ed83e107be123c41388a70f061d2a192c8fb0a8a23d212cc99b0a8a265a04ac0950ece168c2c2818907c20f7c1928b33033e3aec7ef831906aa0dd41ae80990de63fac3a4889f0ff6061c2858258864b025447a854f064a04fc7f58397068e0fdc20f88e887ef1d9c2d185410e121d5445888a107cf29a446c43cf811a05ec60a803900250c962d1858507b60f841ef83251e6e3e8404c88cb030e1fec2e38825092223c2192c7670b4616141f083df11b229a444f87fb0507061c4654095917e154c04a855111e909263aa87570e121a0c12440958ece168c2c283e107be02540c383ab0f9e22c41414095812a0e941cf8325128e250c1e5c38d1e890c967f880911315025604a8325116e13d43b385a3128225242da841f044a1c9c4a1833905820f3a141c3cb0ea902561f38091038e2642048c5b9116e13d42cd8189012a398c72e851b033a1c041aa835d08020a0c1eb8091005d02562dc84f5020604541f88095005e004c213824287e316e427a859b031206b473282a1005e0d9431943e7838e251a1f1d08708d60ff40b2418f8ce6063a00ac0cf00290f560e3899687971c2411243c98a1611ec2708741005a0fd401283fb08490f1e8038084877b025416543b98ef60aec74d4347827e0cbe084817c864f0f641568e78864b16e4159410189fa05240808d8c863f1a5c035425987b60f7c4a3893b12961db412c431d8776020c0d542ff8366098a172c1bf12210126172804885f31d9c48442f78b7e0aca172c4f901090b2e01087be85670e341d881e885231dec221427b9eee240a13cc1ef063909de2a3858884df1de46aa418f87b60f7c2c6880107b1002e23d800b09ea063c0c6826f028610ac74b426f8052004c203851a84db157c133c3bf0261099607d81ca84bf0f841ef85a70ff22c3a0a7c2c9029d096e20f80c917f63cfc27d84fd0d6a130c0b28403010909661ec8673114e209c249424f8b66165c2e94249883e1a2c7ff42478e3e3d9a122c47f0051090e2dc8e96848316ec3b140318592412c018840a8473096c05a42379c4e349c1078de8808708b41ab82cf04d6112402180128443114c2cd8189083e0882112c4530b6a166c0c484f50a763d9c110c42b005a002c24084830011087e1fd859902161b1c10c8d4509f213dc01280a503fa196423942158cc213a423940e38b66051c1eb40158b7a11ec2ce808501c60d941ae83d7002a3972071c18901c615fa106c3930341082e1af8e8a80130024192420380120c9a0ffc0090889)) (q (ReplayFast.packedGroup 6 0x39721d9cff113a60b041c985b90df23dc40748e5d0336159405180a9010a00bc073835f07ad018e4ea80631fe2291c2dc8e65035a0dbc1b08a59031e00bc80382e31471018e7f88a4713aa0e4c06a834b00c628e452c82e386720b8a1b7cb1b07e10926272824886d304048038177010a0534017813b031d0d2e08083c6864b1db43b38a5e811b086416f825a803f0b7c7f6813f0a82007c7b1806d0aca004c046820c84b73fac1af8fed027e033c0e582651fa108660b98ff71fda3fac1b08355027e096c0c0817d043200ec330903d0dca1cec3338723035e09c479484e5083e04141fe846a84b73fb409f8219048b139412d4219830205f401d8dae82331a0c08c411798720fd410c811704890c560548012820713e40814303877608b41c982df00660c7404181b320423992019c13501f600ca0f8c77b1f5d059e0f8816685f30c742b680fb1acd0bde0cf869d0ede0d5464242e989c2038a16fc39320e501f609884dd07fe01f423942b59d1e29a2152c0a30aca072c0d980e685270ae442e426d88f209b213dc5bd0abe167400a88a3056a0a82018c38f03160b2409e83b71fde39c40e8803084bb089c82e425784ae09741b940eb8e823b5201bc03701d509be01b880c84db00dc2f24259806e222a0b6c0370f0902b61c58258807b0eec0c5867f071e08b415b867d007a2f1c0b680ad00ae32041b7424f9d7e13e4058421587f608520fcc8a1211607e478042418726080a0fcc55d05bd04be15b812e82970adc11683930776062c33e8bc71eaa015c151836f01a603340a58c8083c7020c82c418f8906407a0b3c72b1735052e2b481d2825b0b0473e411b8752427a071c76f04f501de1d9877307a50166096805914f201dc2098a7a80ef01dc02c877914f101de03b8a5b073e1da402c8a79025a059c15480e313ba391430e8a4f14e60cec2c580d90de613b40068a6481c701dc52d805914f2070478889f480b301dc52d8059025a052c53d82f7054901de0b382bb00b3016452d81e314f21de409681670552038c2098e4500ee29ec5278a730ed20e7c08d8a19031e290208dc26d0ba9038e50f8385025a059c15489dd038227d412784eb0d7e29b407180bb148229ec1a18769073e046a0f1ca5b02ce0be415e4059943e04b40fc8a790b6601643be8dad13ea110c5398a410f82078a0fcca1f048227d40c281c313ba04b41d8838502ce0aa415c877b1462408c221822b06ae29040eb8f99149e07bc19b84cb0d0607e405d876714f507e66ec81f91b3d090609681b78ef635820dacfcb1d9e01bc6d3412d836a282c0b382a9025a29ec149826f05d2296c0df81b7073a29e44fa8a191d7629045398241018d0ba6137812d14f6282c1c5830314f206e4174430387663f32137c12d14f6282c1378a5b037e06dc53c835b13e909be50f812d14f60ecc50581610ee627d47e181b904de2902149c12d14f61d941818a5b07663c3414943038eca04b453d8a0b037e06dc53c830313e90a4e50f812d14f60a4c174c16113e90a4e3b2812d14f60ecc7e18a41141606e4137ca790b6236b47ce8a730b2a1f04536412d836a282c0b382a9075609bc14982e914b606fc53c8a19148204b475d8a730682031a096ca1f14160ba452d81bf14f20a4c0b387790baa1b44275873b14da1c2409683d885d3059c15d82e9149e06d41378293143e0e343bd83d306be41845208f6905ff075c19b8d9e85d30f2c137429384de1d9c3b48a791caa296a137ca0b13ea06dc52d81b90efe29e2136ca1f13ea059c36584eb14da02dc3398fce836b282c4ee81bb14b606d44fa81bd1caa29e2120c3350525059e0b385af04da090452d816713ea06dc50585b30826391453d8a4f0ed20ba45208335058203cc13742e993ea090452d81b7141609b40b385b30482296c2098a7b0ed2059c1208a5b09da1de418a8a6502be10245368a7307da38741e28e0484db09b44ee426f84de29ca136c24114b607044fa81bb141601540b340e3872232942cb8b5f0226038c5e8842310ad038e1db80e3011a220a120c88502cf29e40b382e914b6052e0df8a0b038e27742df8e6d149e3ac451881c513ea1db41be8241143e08ac156814b1482424419a8a731e063f7c1368805013229b43ea86731fad09062df8e6d149e098c091885b077e3aec53982ff148229a444f87ed10521c2412042ffa00e3e8404681b285d3059c3b9808882cf29e41748a3102ce296c17cc1bf05f1010e02f804282cf0ba45188a79075e059c4fa81b905f33ac450542e994f229ec1d4885d14b61dac0df81c5038e282c4fa89dd0b0a0df417b8a1f04560ab40a58a412066293c84882c1066a29cc78180d91fbe042c40280990faa1ee4174824a82973e8479b8099029629b217bc1c713ba07144fa81bf14161dac75d8a7300fe29048198a4f055e424203fd0071cee3e840848565014606cc03f835f01ce072a0acc5bb0bb61c5c0ac42e580e60b2a149c293149d0ad605281b2854b3ac451842838cc21ed213dc78f0d3a1c5c309805f020a197436a41e39f7629b2023c1e310aa011a081c1031d65097e15a84d284b30aec728404586d200b201bc04504f6070c0e281b911c622fc4658b2f11f6168412c877304c62b9c091803684b301140c2827b0b0e071447181b91196070c45f8b2f11f60964484825f2066) (ReplayFast.packedGroup 6 0x151402c414d809a05bc0a68176812b16742dc847b010a1f3404a84c68623071c4e842dd8b220dfc04e831107b2227c454828f0f2a0b72199c2c1074241fc25743118ce6027482783d885b7410c12640c3826e030a113c38111420c42109cfc105b61d1c12641f983f22012108c3570665039e1ab80e6841f084c1078211044e337a107cde7041e348a109ce2319f6084c6e942cf83ae2ac207fc2cf01fe3cea18dcb1311661fc418d43ff823622c21fec3ab02561c3c7988f7887bf385c45a4351880e129a190c5ab075204ac3878f79064222d41a88e1687bb0e7c403428986760a221dcc2c920c509862cb8260872b19cc1ca83d8876740141ec439596fe229a170c2e110f508ee11d87fe86630d641198bde864f1f7c3f88272863f0e2456642bd85820af2187c2ab207d04963b7812483d30e4c0f442bd87420af20f4c3bf0b7e07a20e4c38f045a072422042d386ee0ac40eb906b05a30d441754241876e090215ec33f08190ace0e189f88543153402c42878a9a013402c408186f20ddc509404d809a3ac404042798ece2912040c04d05ea05d485640438002010a026c04d05ce0202046c3a104f10206046808114e10236040804d077227647f885b9038627c41598a6b0ece0a44046427983de0a1a057c47504410206040804d015e273c0de89fd146a16e47f882b30ece289c51782e305222892057c9cf0386279a040c0af01021d9c4f04081815e01343bd827908863fc42dc806101022734115838507b227844e989d11392227c1d482c1030a0a3a09dc76713f102be02682791fe216e409d808185660204057413b8386013409d855313dd09e6030804d05ea09e425e87670276217415489cd045602e405781d715fe0eca13cc04d037a0f7409dc13b01033d1c20f84e51dce2a6c0404273867e09e209dc727004503261f88164801306242cd80c9044208740a684830011025e09d809684cb041c13242218312420a0fbc741089902463b7831e809b42b404881c7139e3fdc7f88091038e0e6c03089d3139a27643b683d90266227c19a804d115a27444f08aff0b460924057415186f20cc2099c37d064d024685689d51fee154c3fe809114a901367f8804d0265024e732836104e60a82043d0150e06006a026c04d083e021a040cfab20ad013602682210102021e77384e5010e3eac54d8f3e81031d9401682210b6a01841688fdd03ee316484a90b702a202041e0853d0aca15d42bc84f50dde213c1ca837301261aac1ef84c483ef0b443b2818b03ee12cc0168ff7210602ba0fbc2d101aa07dc34980cf1fee002405741f7844216d426285751cb23cd415e90870d1607dc00d872f015e186c36b42d1a15a08842da80611cca0d5416986bb099e352c16842d38b6a39941aa822100c221f426382d189062f7c7fb40878cc2021c7734221883e1d9405782211fed00262298008857b018415e4043845a010a12ece891e4d06b616981ac843b1d0c7a841f381460c3a06dc0271a4d010e0f9804301b60dca021c2d103ea010a01fc03f0076146a0c9cde51a8e38820b5c03f02d5058e0b18193042208746c34237846e097467e82131bb1064e0c98db887f316d433084e5083e1b6c36e90870d32017a02dc6e500b501a679e8069078d0fde84a90b7023d08be2bd8fff0059025e0098083012d063e117818e8163063405843f18e06197439e4245827e3fb40e8817c810f139420a8244809b021c02642438a421c8c12143e388f61384262419789c216d420f866107c6065a122c4e5083e16d4122802f019e31721f3cabd0aa22a1a18ac0290a39029e04280a6831b06345ff40a7862a029c00943e186820cec51b43df8da61b3426043dd940a154c4e543db866a29321eaca5914d228e218cc319013d0a5e2b2829686333d9418c4315862a004a010c47f0041097612e823684e30004138424389ea0734121840515310c5609d8a8c84e7159c04b4139859e0ca207ec4fb0c59032627a82210191028e0a181388107028c18a40638b720eec73283d70292020a030c0630b82018473a823481f307bc83740a989ea1664565400b8b6a002a030c06300c203f43af90ac80c303f403087651b661db40548fe314bd018607e875f0726067c16f80fd043201840df8a59147229a444f854f115a295407c827314bd03e607c8b1280c3018c5018063043227fc1c9819f141203f45348273113e22b41c9819f00c6282416f80fd141e153c030858901f31c241868b4b01f10f1e2158540827304e400943c593fa06f44e743b993b206f450343b393a206f44ff40fd9cea03f21b7c13901f605f21a5c54f0b1106b609d837281fb03f43b680fd0eca02a47ed8a5e81fb018c85682df01fa06b207cc0f9002506b603190ad0726067c7ee81ad14be06fc50741ad869606fc1cf8a09035a27fa1a5ca2914b228e450183a70359086616f80fd9cee03f47d085650146004c0a18052835b168c534889f0a9e22b4124858880c708641dc8062811b292c1718a3c80c702340318765035a071c3b5813313c106b63b280a90266297a054c74f0649018e04682191cbe018c0e389d90b060d2c7f889d3072616e473281ad06de0d840a4814d13b6063c00980a9200e066c4e886f901d20b0419a8f7086970d2c4e8804113b6397c4ec85831fe2274c19a83b280830e4c2cd820d0082)))) (q (q (q (ReplayFast.packedGroup 6 0x153c0cb8bb281b706948198237161e22c44508eb114d2006205ac11b1fc102462c282d501b6024405a420585aa02d60648eb12159024604882d50435024611c8f3705aa02d40488fa120d22e1c08483b90a4a117205ac2391e6e3e8473b85630aca04241c8815f030600e47b780b5046605f40e9901520c201c41af8205053908e606d82d504363e1211bca47038a27aa0d2c9f9038a297a09dc2b313c1036e16a80db046d0006000904081b70b5410d80870712069416a8777006a02cc3bd80911f862b34292835f02761bcc06d889f115a15145608b0f1569086e7588018834b06940dc81bd037e091410d8a81171e22dc0268500843709140df8239116e296411c81a5043639dc2b281090a9e1624123817d0772074a11cc239048b1ddc10dc1bf037a086c4ea82450436094c73b8565116e06945c781bf14b2295c50b804f113e22b4589854f0e1216242a28f6700b1094e0df8a5e848b086c11cc1a51f09086e16a821b046f00d4064415b8a4a056a10dc087034a0bd40dc82d5006a02cc048854513e5081615386bd07e2015a0afc1090722062416483b502be19a20adc10900f23cdc8348b870772056c19740db8a1e0c0454e4027804e036c67e4027804e2b6c6cf40278436009c6dc41d39f423cdc5c3906902b505c623d83f4816316d423d80b08003000417d413b984204ec054873482bf3e340b8413b8afa3082064c0910032153417a88b7017315144ed40a98bd2179c39440a18ef60c7a04ac73f0b761332048c0590142025404880c903721214026877700c202a4043813a815301840dc8485009a0e243bd808710ba0f4c1f889e505520d7c1158673017209740ea8a910d8a02a2064c7770b060e2404a801900c2057c50783a90ece278c0c2838713f617d4115809d11521e5422383d9070a19cc064415f80c21214043804c8123028400c815f03a606e404889f100c2021a0e9c15f009a169405080950032170403081bd097e3a844e6859d014a08ac0e9877713c21d9c2da84e108f610ac3c98f590d0602f41558204841311ec27085b507c61e4c21481fb804a1f320afc0a10032057c503809180c23cdc04841658cae1ae4362840f003502a611b8163183a4142048c77b07e202a480a85b509c2065c0488165216e40ec1f18fad08520094254415f81420e2400c85c1009a1dec1e9835f097e30cc0cb815e8143028402c40c9913e229c14787d7057e31c412940a18192025400c82090eda08240fd81bf00c2013411c8e89038a028454f833b026508e60308fa113f602641ca420980d60c940358abb03f6280c7c283a700d62bfc030815314be296444f88ad0492153c52a41fb94ae064e0df8a06821b08ac1558fbc801716d408683710015057e1f3854f0aa62a22035c76f00d5032600c8b8e812b289404a80190192057c5998a2f03f60324043815e819327f40df8a288123138480a80c90f4d021e1c4810903e20b5c03c406b8122244c0358691010d047673b8569021206241c483ad0592047412b8ed682bf27f40dc89e6811f41b40478238812b0f1400cc095003228e473a8095003228e40af902b04f1057e0af8095003228e43bd85c70762408c04483571f3206d40288f1302c61b440c9415f812a006451c815f03ee07f62de838d105e005481c41f793a2070c4f441698b7a21cc14d83e282bf0a1c4e8405180a234a411b40a782123e8484d8266812b2f34148801914be1d9c00c809503ee018402c80a70223151452c40a7871e04445f48705014e399c6b18c7502be0d7c16684e502d107de00c824500b216f40fb8a5702a6227c73688ad161e291a0fbc24500b215142a58a5903fa29520b3c1091f42059c84d820882cf0e4403f9060812b006414889d505220a1c7fb8349012a0a820a6c6830299025680a81010b7202520abc09907e50436270850b045e00c634c847b03ee05940128405206d00660e28019006228944f38347116e01642a28a2e8063071400c815700c2016401889e905be04341338a44821b0df43b6903302b228da018c1c500fe00c44fc885b077e043409881d118ea358c37f8166806307141be876d006227ac030805902b30abc0ac4157838a00640ab8a1313d21db42018a4518a209ec51e83e10265100e3b6839b0b4609ec51e867307b2227c45388ad0fae3f5c04c90331fbe28dc51f84190a9e01641248a3a82af00641e1815708063cdc0848fa11cee16142b1840906230c4473244099f42026479b835f077e017451184ff14e21bcc59b4403838a2f344fc4157803210241228059080604247d08e770132158c73681571f4202641c8819f00b2161420586f30a8a2874339822b055a4112205c05d208e08220abc37d2152286c525822b083222c43ea88a1049636c40ab4403838a091402c837d13ca0ab4201440986fa071479b89e5055a091402c84038ed607142de8e6d13d6056619d83dc821b0efc0ac8d63021a099a053c4e10b7a062c0888ef717d21c142cc88470a3a07dc6b18001014e012444c842d0209100653b8b0f14990c467b7818283f701840b7414d817a40d204ac4e1010a02547d38f590cf607ea00cc3c30032071c7fb8311116e3fc40b789da803300640e389d280332f3418883c3038e3fdc4f080190de6055c44f88ad0832016402681010692053200cc8b713b60064823814d02df) (ReplayFast.packedGroup 6 0x3ec13280850125008633084e9042a0fec081846b00ce01cc77580211f2904367ad8d3f034503fe0c58599043a114c27a8243039a0c12070c2b71d29036619b812c81930dfc0eb834505e503160518fd3002502d6160822b03ae0cdc1a940af8556075c11583a105820cdc7e0874506a502a672c84c5039a0b6201cc0391fbd027e007808b037229fa045c00f00322a1203dc377055e3dea02dc4fd03e5014e32e81648063138401840498b163e5a003c5bd000d011e1bb80d8804f0e8408640238eba05a2007c2d50191002e0ae8286800f062c02440038016000c003800f1666027c4fd400b804e06e400380030016009c59980910b0a27a448780230de61c24180889f114a22b43f48b1313f207fc06189ea8017009c0dc800b001e1622005c0910006001c3bd800d10aa2ccc007800b10ba152c17f82b900b23a244f54027800e000c02d80530122011c3bd86610046075c0b180271b3e36e4327807b04463b8c15c8d9480b7001c42e8091001e27fc00382b90122000c023877b001e16240eb854b0b8e0164065825d0da2058a029c091001e001c0018b330015000e0018a1d0006014c0548007013e0e343bd8acd0116284450a8545066e07bc02d805881530244509409f8372279202dc25d1bb1014e001800f13f5000e001800700a60e340488a3f0ef62b347b482ff1499014e001800f141206e44f9400380a6001c0488023121e1dec330805b0c46027c1c6816100062b34054825d02c5027e02980070122003c2a2805905ce065c2c08385121e1bcc3a4889f115a008c384800b013e2c4c0dc89f8813f278c3e08a0680a7003c1a5400b93fe06e44f4400780a6285c062858300a602d41ec8673114e209c003800b14b2042c04f819f0f7e0fac1ae8099015e124a005c00f016a002c02980c507b2001c07088a50fd2024451c86f9083e08c40618a4681c3162407c854f14b1001e062800f00a60f6445387d70ce60e1400580b5012201640b78a590216067c3df835506b202645c3854b0b1219847ec8a391452037427286a10552001c0ee40c580a6002c52b40c386fe075c06240538186003c02940c3837e030c07080ff001e17d433988a5114e22ac3f487d70f2e0de485c80d906820b4c50080e906c5043e168824a81ff003c04889fe81f3042c27a80390f7d0386005800f032503661cc871c8187030c05a810b0016003c04881bf0f7e281c4ff85f5013219cc45387d721720372061c059001e02560df80758a8a2822005c00f0016285c029c1bf13f5002e05a800f012201d4061805314b2002c10f80590a961622029ca3914d2229c3eb88a50fd2227c45686f906fe16942af81d7012a0264052830f14522e4c52f83ab00a61d52061c0750185014e3848053148e031619b82ec812b28e40eb837f0b3a3f7c6ad81a107aa2964074835706aa229437c87e905e20b045238aef02dd01d60df800f012202d4270847b13fe0de42af859d031242e40eb834100ea02640628a09021602542b68031049e1e4a04ac585037e0254507839f01b21bcc3d840c586f229a406388a7069e40a203acfdf1ab6282407486f900ea29a2061c00f140502d60078f8480fb04dc07f4053a13a0ed40618012801f2f3403e800f00b213d409f80531fda033c014817c809f0b0419a83e88073042c2cd8f610a361c04062400f809e01f405a8fdf20d2067c1ab865106ba0d542cd80e1001e00e40e740b584f6013e2e38091009e02d407c8a12816b02d40278116816b2794027c10f016e013c0c2811b076221743bd82b9204600641ab81351f3202d404e86731a7a1b2c6a040b5949602d4516411b809e043c0d281c514ae054c44f88ad161e40cc523404f821e27c44fc804f113e22b408d4117838a285a07cc77b20460d5c1d8885d057228447cc80f91429043e2e3811700fa062c048885d0ef60ae4811801906ba16f42708031206a012471090a50196043c3f94135876221743bd82b9204628d41ab8f9914a603e60da80f8822f045c0d2411b961e224a08bc07d026a27b408d81171219046e03e889f115a2c3c08d80f4826b161403e81352116045e33581170a962eca09ac1c500fa227c4568b0f13d6046e2a58e6d1fde2ecc2b781e709d23d2477540f5838a291a073c22b030a0b7203ec0f51d620064073807d143a29ac51781b714b204cc81983da81cf151402c807d00233fb409f825b0022041c1e7820681b739b409e80db0ac6041c0bc819c8067157c019813503c606ca019c3bb063a0f5c07d80330ada039a07ac27b00f9036e736813d05f101f603e811b18a203d450e8eb1003208cc0c28a6b149a036c517423393e603d607a811b8122046c50e89f3030a071451f8a59165e016475882328237046c11b854513da2cbc02c4237812227a44f28eb113ce0ab4819909113d5036e11583a105b902ee156833507b901f604880db030a071403e8c51046e287451f8a59149a0e0c1608c51149a216c05e8773011202ec15482950d060a2c517423781ea01f606d81c5023629641d88b2f00b2152c531866100f9046e2e181c5030a02442a2854f00b23fc47f58b2f1606291c1cb81a5142e28e45d98a29023622c41244233945e40cc53b8a4d07fe100206dc9f301b603d607a816e81b727cc06d903313f23ac400c8b2f00b229a444f88ad161e27aa06dc0db00b2)) (q (ReplayFast.packedGroup 6 0x10c00ac5af000628cc00a803900ce00c201cc039008a3cdc7d0807f0132029c025404da00a1d22025c00314ba29f45378a210ed20e52022c003002a290a01cc039008a000c52e8a5114fa0df43b48158808b005401c803102121494041876f012100e600a8039006204741dc4039a066005401883910212189c33486f30072000c5068a5d14fa29d40c385a906fa1da4278858b0e92227c45687fb1f9211d47d08e770d06158c3c984e504ed00e61c8810905923b5c0c48d831f423cdc04740318006290a00ac01500aa000c519800300620e0400a8bcd14fa1da48198a5105820cd438780bb04fe288444f8ebb005500c60018015036e2972015ca6914e900562d78003002a283200cc003141900560158031000628cc0158015003200c63bc84ed009617542b684eb00710066001810b07020bdc53e87691d763f7c510809901760e54528801914dd00ae2d780030062005453a8a3314fa1da40154031800600541ad8a75146600ac0018765030e35a43c78a510e1204ac19a83331442038c272854714cd00ae53488ab0f2e01ea00ec709003900562d78014803b3f7c0cf810b00fa01cc0a0817b00ca084200ac00307020b54007838d166639d43bd81f1159a0e5c7b4801515662afc5588ab9059e1be419b8bcb016900560c38003146629d437c8014803301f408a817c802b000c5108a5106fe02d2007c00314b9002e53e80038006002c0e381bf078617247fb89cb001e01640268ff10b7208144e989d1066a00544e7806300be20240558d5b059603a402489da802b002c0e380030b920f0c7fb800f00b2013410289d1037e272c7f889d3066a018404089cd002a278407b822b02a2200c1898683026d003e0058003038e06fc4e58eb10016000c0e3801513c206fc2e4808b139e0ddc00789cd0176274c2a289db0016071c0df800313960edc4e783c31fee17242de8e6520120f5c06782cb003a0264055839513b1003e00583c300063fdc1c981c7037e022c00a89e1139617242a289db16363cac1208177009e274a001c00b0062000c1e1883a800700c42e4800b038a00ac001806100b2003c00c89e706ee16f4736815913d500c608b800e8057003c2e480030016071400a801713f1003e00585c90006018402c81bf0786170411a8ebb00e9002e018800b03220bd4758800b032200c417a8387038606142e4800f013e273c0158059009a01847f889cd13a608ac6bd889f14d203fc4ed402b8062002c0e18015032204ec4e783a9013e003c7fb82f5030a17242a289db0ef600ac4e6822b03ae0b744ec81eb1b3e002c01881c30b92064404f854513b6061400a813b139e0ea417a8ff70ef600ac4e6822b05ba27642cc81d705560e1c2c3821302ae0a62018c5c9000639d401885c9000639d400581910b8208d451480190b92002c001806100b2064400a81a50b8208d42de8e6d01b203d2018c00b032220ea005c111006201140058eb105e9002e4e4800b001e17240fb82f5031611ec3bd802b13ca075c21b80b900b23fc42dc8e7f13d60b8c4f940b9868a27940eb8549020627ca022c03102223fda018c03102ea00c47588148806300c40888045026a02e2022c0b9001616746d4838d105e003c0c485c9008a06f400a8a0f1e8a03aa05cc0b903fa041405c859d1b520e34417812d001e06242e480e5008b016423d85b50792047c1fb80450319041600a84bc817304b41c681050762013402c838d040602e2096c00f13a10416082804d00b203962e489cb0ef62b344e98337040100c60888153029200640c485c9026200c42a88a59025a154452c859d0b9210845238021076e00b42de847b1cca402407280cf05c900c608881310b9205840188a9282c30444281854500b23d1c20e4153802a297a0a4c1112159036606c8418822317240018e75022104f61dd81ab07ae0334069856d0ac60c52088c11113d9036638788b30fe20362088c5c900063aec030811100b103ae2e489ff1396108450040e1845a0e3c0e481df04d1017e066905880870e4c0c4830d0d420adc11683b501d603840fa804300be09aa09bc4e10b7a062c425842b026d001e7cd8171080e001a09bc3e309c2167423d822f031a10a42bf807309f607ea003c02d000d00c623d859d0b7a062c2708031004240d4016800701560d4209ac1fd001504b61e48058823711ec2da822f21120822082c00b002a278204ac22100b1024678d835f0f1e184c38b8e570209005600a85c9025a02441c7902b0b82018411a811b00b202542e082350b9202440308059071e046c088412d825a005600a821a825b00548158a39037e27fa00acbcd002a40ac7c2408785d2021a00acbcd2056172400a90ad1d76000a043c76f1726021a08dc19f2159005681585c9002a018400190ac802b016404a902b0b9200542db8061009a000c2ce90ad077e098c42d9009042e05240398d5b023613d41de411b8b92000c16a884109763bca00ad02b00b216ec08d83bf022e216c80480cf025a0b2c09880ab002904c600589d4825b40ac02c811b022e140208dd02b0b9242b40018ebb0221045e2e48017000501362e4804d00c2000a081c1eb1b3d021e270869d0f1e184c65387170049020e0e9817c80cf39d40434017820603ec1328067002e020a081c2df02620d7c1c9819b054a3972033c5bd020e) (ReplayFast.packedGroup 6 0x103c3418e69011900de2c8806100aa1dec42e82a904560e1c1d58485030a000c16a87ab03ae018c1d68acd1d120d5c1ac805909c242940658043105a20cc04b81a7018202fc01b80b1013605b427982c301bd02c614c8074812f0aa411583ab0162048c21d87c50f8e1f5483f82270fc2025c162866f1e9a1a1c12c40b1865a113c19480531d323dcc36440a99b221d146c940a3885e018c0518bcd0015028e007803f067a0df43b483dd014500460088058814f169c051c00900b1027e45087d5070a1d34752824c812f0e140ec86710499024e0c3826f04da208c05f8043087610d46e74013828e04e40094091856e3ad2038c85900e2082a047c10906c502166cd8d9e80eb0dfc03a8194805f017c04e804480133fc40318085001e004401f802f006200e47a382e3005a070402e8009008902160178031070206dc0228185010a05cc02a8eb11fe201840578062810b06dc0228011007e00bc01880ed1fe2018c19c802b01fe0b9c02f800b074a3ac403080e702e60152017cbcd052200ba013c327004d016e047808c805f3ac400881e1005e01841c88b5f06d2066c2ce8099009500be008803f029e018c007833d001600e4030800f002216e40c581e11fe20404089836900c605dc042802f002e0154732848301260de4115815106ca0664401857f062614cc08c4029801e0abc03040119fda04fc0c0817d0076033c0e5805b03a2035401480110241023e3a8827281170e6c11581f902a1020e1918fbe81033fc403fc54900b101460288f1302c501f615c806080f70e0c3ec825080f332a40f28d291e26083a03ac7bd0f761f5c3f4810e80930d140184015836e006403183a3030e00c41c68381009200fc00a819f00aa017437c807514d21d947d180b500c101d645287e90185012603a838d036e00640318031009201742cd8339024e057417381551e1e015408681d71ac901d60db8019001616ac1c680630062012402e859b0672049c1c082c10746061c6d480e900ea1d947d18061015e0af402a87ef0fea397c78682bb0fce1e2c3e4836106ca0bbc17581a90de60754140826b07fa025402c857507f2226a03ac00b02ba00c403181b7003201a418d8709044a0162024c33907020b0407780490df21d9417787e5024e0e8c3f68317030e0a3c3e18fa300c208ac13e805508763c3c005407386720b0437c8dea80db152402e4069807e018c01884210015019616080ed20e9000e00188fe80c7000c5284061800628ca02fc00314dd01760018a7480ab000c5104045800627da021c00309b100fe00189de8073000c3b2876912da29f200fc003002a003402c818914420044506839d1fba29f43b4803f0b3a157c00f84e10086007401c80171466046c44f83d104561a0c3ed8790807f000c00680590022283400a8a4314420e747ee8a7d0b561da42da8a6f0b1a0f6444f88a5115a20dc1248f8314ce03e43848a7500721be41f6814506c614fc07483e48073000c5218a750df2294419a8038803f042c82a801f007d010e2ce836d01ae0344058836b018900fe2af817b1ab6029405140398006290c52e80811442283400e8a7514a22fc40c388a51156031c16087e9047500ae0018a4314ea0124528401f8b36042c27a8fdf007e0c641b7817d028601ca00bc00314ba28841568a32802b39d400a800d04c2016200ac015001a016400b871f0726067c18187090006290c52e8a7d141a29d43b482b51625005e0068059002a0b7c1868b4b01460f1c0094015802e003402c8261001a016400a87270e3e0f040d782df0726062400f904d212a3bbc021401f80060b7c0068059031e028c00a87270e3e0e4c0cf817d01d22b4c022401585be003402c83930312007c00a909500d200ac1068eef0ad20a5c0a28fdd078200e200ac00d00b20b7c1c9818f0146150412a82971cba10ac00a40458006290c52e8a7d14a229d43b4804880873cf413881ac80730dcc37487370e720a3462a402b828601b42a0401d800600ac5214015820e03ec04b400d802a0034084801d075e3cdc73b825f00f2158c1888015001a007412f815a8067000c5108a5114de0ecc53e401d802a3ac400e800d002a057c084852501050076001800d0212303400a830302be286452e8a0d14de29441be858d0256007453e8769009a1bcc02e82bf067603c200ec125002900362d78003148600540ba8003001e00343b48765002a3abc53e400d80060034007801514a20b0419a801d1442010c5378033141a423c01c404380060ecc01ccb9314f90076001801506060494506908f14f900360078015001a1da40018f9314f900360018015001a04bc06d800f1f262b0c1c08a0d14fa28842d483410562031c1e68a75100622b400e8f82801b003c001801501b628342d48f9314fa29bc01c8a2107b2227c4568f830e1242741c0858d0ce605fc341852500861bcc37c8db714ea299c085800d0e723d8432b86cd0f6a15b40544043800600547c98a7d01b628342d48a6f007228841ec889f115a3e0c385870d0e12229c3eb83810b1a19cc0bf8683030e0ed413a80430b36042c7ef8331030602647b782a305520372021c00314de0f644528837113e19cc2c688ff14ea13c43fd84770d1a21dc43f82591062076c1f7850d0c22151c07486530e72060c53384db02d613941a08e1a8073))) (q (q (ReplayFast.packedGroup 5 0x164048804d01a60334379876101c10096007876907320dec00888b90f2e00a41e6402380460494030402390b602f41318123001e018c13a8ae90ede1a0c57380290e120a22009c001000605cc0f04005800640cc0f080ad000300cc0f08033006e002c01f8003076200043848005014200c402a804903ae1dec566808906ae0ae4195832d195201bc43c8084800b000c148800300aa00cc01b800b0002018c38780590b720e94022803f0b221c243bd83b10706061401880ed05820ce40eb80650fca1fac3f483d70fda0a3c3ca88a502460c5c114822b032a07b4030807d005e08f411f829f1f4601cc3a6874b0d360d5c02e86f301fa07ac01280a88003006c02a8033006e002c1d4822b0ef6000c1d880a7007e01141c181850556000403180130eb2010c45888b503da1f9c3c587e1069a164418f8031009203b411380c90e8a00140284013808a06140018055070600cc01f80370016000403182ab0ef60ec4341831f00060024019803f00aa0114018804901da075c009805f005e163c03a40138b7a40d401184e107c6035406790a50506004c6ac803b198d000615583a904560ec4053818b067e07bc02186830012016409485491e0a009c199805d0fde02f401887050faa1e2c81a8389057e017c3398000806f2f34001403380062f340018037187a000c01b8293001e0eec005876900ee00cc03c404f809e016203ccfeb00b101de01b875d000500de02280550706000c0c28061006e017c03b83b10ef60f4c148835700623e6403181b503de0cdc0578dd880ef002c03083a900aa08ac053800f002e40cc0318769002222c445988b511721e2c3f887e10f2e0f341858309060e010c0a6828480232c3c008404387520f7c3ac4037801601841d4805504560114242858f013a02dc01b807710ba0aa402140778096018201bc67300a9000e02280190006017c2c7803700160eac11a8e7500aa02dc04e885d05520ae403e822b0ce6010e02a8383030a21ec03d82bf01d2010c1c482fd0de64112021c055006201e40eb82991a6100de00c8037074e0114001805f0b1e061411a877700ee1dcc01883750716022402a82a9013a19cc115807b05c2411201bc2350ee601f40444003800640ac0438003846a000c13a801b80fa2172001c045003212fc11a800b1cea01841c385910b560eac242818500060154115885d0ef60aa401b8031063e3f0c059806306c201740f7801b00b21c3c09584f106421a1c34284e11e42010c0468259012620642b083670f9620e4352852f0a8e030478b408d8dea0b1c228404383b21bdc33882da80374054029873b07e21c240d887230036) (ReplayFast.packedGroup 4 0x40db8019072206243bd806707a600fc1b08365024e0cfc0f78d7301063762008c01100aa002c007837d0002000c1c888b700ba162c00a80050212004c79b8fa11cee05f400c818300be02642b285631ede19cc025817f00c21a0c038401580aa003c15880a28023000c000801104320012009c00102ce000a008c00f0006000401f80a3037600640a58028800f16ac00840038006003c000801f085e001c0018039001d001e009803100060004007801f007e001c02e80ef06860204015401380060004007801f085d001e001800f0002007c2178013000e000c0078001003e0054034804100b1005600382410001004e00081e9000f000c0078001003e10bc75880550006005c0034011814e0062003c003001e00c4000801f007e0d0c0308151100a228400e81330116166c02f866b0042021c23d84e10f9a00b404a80a5015606ec0348019076e051c00381aa800700041e58002800b0004006805880070054000c003000205cc002800f00c60cec02280030002001400980230016003c3b48063004a00c416080f300ba009c00888b90f2e00a402340278ed216441bd83bb004e1bcc0268078804f1da4581804f0279009602280030002001400980230016003c3b4859106f6018c0c5838f004a0eec15b822d0cfa00f45818bc700ae)) (q (ReplayFast.packedGroup 3 0x1de4000400589ce0002001c5d50003000c00080070c4e0174002803f001610bc004807e800b001c0018001011e0012005c003000e00041c88f44800f001c0058058800f000c035800680170004006803f00da000445b8002800f000400580110ed2003c0db801900c6000c033803f024e00d4030876501120aec02a80070fba1fbc02d400780c6002c00880030ed2003c01a80610002019c01f81b70032049c3b280890576015400988b700ba152402c90150456162c1c883d306c20d7c1548007074a027c339805f0b3a014c00a87590d06082200ac7652125004e45988b50fe21f8402d401180c60044001801b04ea) (ReplayFast.packedGroup 0 0x50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26567 : (runProg 6 (evenMask 217) (s26567,get4 s26567 0) p26567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h92 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s26567 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z990 20),(R (R Z4772 u8 8) u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1753,Z6432,Z1753,Z1753⟩,⟨Z2522,Z7643,Z2522,Z2522⟩⟩,⟨⟨(R Z189 u72 72),Z3825,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1164,Z4910,Z1164,Z1164⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6606,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2785 u126 126)⟩,⟨⟨Z491,(R (R Z4030 u8 8) u72 72),Z491,Z491⟩,⟨Z1358,Z5980,Z1358,Z1358⟩,⟨Z2133,Z6840,Z2133,Z2133⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4426,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6180,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2330 45),Z7493,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1006 20),(R (R Z4808 u8 8) u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 Z1797 103),Z6474,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2556 113),(R Z7711 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3874,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1197,Z5089,Z1197,Z1197⟩,⟨Z1968,Z6678,Z1968,Z1968⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨Z510,Z4088,Z510,Z510⟩,⟨Z1386,Z6016,Z1386,Z1386⟩,⟨Z2187,Z6862,Z2187,Z2187⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z721 u80 80),Z4550,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),Z6220,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z7522,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R (R Z4832 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u44 Z1826 44),(R Z6514 u92 92),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2603 113),Z7771,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z317,(R (R Z3976 u8 8) u72 72),Z317,Z317⟩,⟨(R u29 Z1255 29),Z5297,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),Z6742,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u120 Z2877 120)⟩,⟨⟨Z546,Z4203,Z546,Z546⟩,⟨(R u20 Z1424 20),(R Z6060 u92 92),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2239 u108 108),Z7030,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z789 16),Z4676,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1604,Z6284,Z1604,Z1604⟩,⟨Z2435,(R Z7567 u92 92),Z2435,Z2435⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,(R (R Z4859 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1854,Z6554,Z1854,Z1854⟩,(R u124 (R u120 Z2671 120) 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4006 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,Z5732,Z1317,Z1317⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6815,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u44 Z569 44),Z4320,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1490 93),Z6118,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7271,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3261⟩,⟨⟨Z927,(R (R Z4750 u8 8) u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6384,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z7604,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z994 20),(R (R Z4777 u8 8) u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1759,Z6444,Z1759,Z1759⟩,⟨(R u49 Z2527 49),Z7654,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3847,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1171,Z4930,Z1171,Z1171⟩,⟨Z1937,Z6616,Z1937,Z1937⟩,(R (R Z2808 u39 39) u56 56)⟩,⟨⟨Z497,(R (R Z4047 u8 8) u72 72),Z497,Z497⟩,⟨Z1363,(R Z5988 u92 92),Z1363,Z1363⟩,⟨(R u44 Z2152 44),Z6845,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2999⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4470,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z6188,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),(R Z7501 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R (R Z4815 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u103 Z1808 103),Z6482,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2575,(R Z7725 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨Z1201,Z5122,Z1201,Z1201⟩,⟨Z1973,Z6684,Z1973,Z1973⟩,(R u103 Z2832 103)⟩,⟨⟨Z522,Z4102,Z522,Z522⟩,⟨(R Z1407 u92 92),Z6026,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2198 44),Z6876,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3051⟩,⟨⟨Z750,Z4556,Z750,Z750⟩,⟨(R u29 Z1568 29),Z6240,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),Z7537,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z4839 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1830,(R Z6524 u92 92),Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z7793,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z3982 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1281 93),Z5464,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2026 103),Z6794,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u120 Z2881 120)⟩,⟨⟨Z551,Z4215,Z551,Z551⟩,⟨(R u29 Z1470 29),Z6068,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2246 44),Z7106,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4733 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1625 16),Z6356,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7576,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1142,(R (R Z4867 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1863,Z6565,Z1863,Z1863⟩,Z2731⟩,⟨⟨Z459,(R (R Z4011 u8 8) u72 72),Z459,Z459⟩,⟨Z1327,Z5760,Z1327,Z1327⟩,⟨(R u120 Z2068 120),Z6823,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u44 Z575 44),Z4333,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1494 93),(R Z6128 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z7318,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 Z3268 62)⟩,⟨⟨(R Z933 u84 84),(R (R Z4755 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6402,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z7622,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z998 20),(R (R Z4799 u8 8) u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1763,Z6454,Z1763,Z1763⟩,⟨Z2548,Z7666,Z2548,Z2548⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,Z5002,Z1180,Z1180⟩,⟨Z1946,Z6628,Z1946,Z1946⟩,(R u120 Z2815 120)⟩,⟨⟨Z501,Z4055,Z501,Z501⟩,⟨Z1370,Z5996,Z1370,Z1370⟩,⟨Z2171,Z6850,Z2171,Z2171⟩,(R Z3022 u60 60)⟩,⟨⟨Z671,Z4515,Z671,Z671⟩,⟨(R u93 Z1532 93),Z6200,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7507,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z6492,Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z7733,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3882,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1212 20),Z5217,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2004 103),Z6705,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u120 Z2869 120)⟩,⟨⟨Z536,Z4132,Z536,Z536⟩,⟨(R Z1411 u92 92),Z6036,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2229,(R Z6948 u92 92),Z2229,Z2229⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z774 u80 80),Z4599,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z6248,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2411 109),Z7542,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1119,(R (R Z4844 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u44 Z1835 44),Z6534,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2617 113),Z7810,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z3991 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1293 93),Z5593,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z6803,Z2030,Z2030⟩,(R u120 Z2885 120)⟩,⟨⟨Z559,Z4231,Z559,Z559⟩,⟨(R u29 Z1477 29),Z6080,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2255 44),(R Z7122 u92 92),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3216⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4738 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u92 92),Z6362,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7582 u92 92),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,(R (R Z4875 u8 8) u72 72),Z1146,Z1146⟩,⟨(R Z1869 u108 108),Z6578,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u62 Z2752 62)⟩,⟨⟨Z476,(R (R Z4015 u8 8) u72 72),Z476,Z476⟩,⟨Z1332,Z5956,Z1332,Z1332⟩,⟨(R u45 Z2084 45),Z6827,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2942⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4347,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1498 93),Z6140,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z7341,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3296 124)⟩,⟨⟨Z962,(R (R Z4759 u8 8) u72 72),Z962,Z962⟩,⟨Z1733,Z6410,Z1733,Z1733⟩,⟨(R u113 Z2513 113),(R Z7633 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1002 20),(R (R Z4803 u8 8) u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1788 u39 39),Z6462,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),Z7684,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1190,Z5015,Z1190,Z1190⟩,⟨Z1962,Z6664,Z1962,Z1962⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨Z505,Z4075,Z505,Z505⟩,⟨Z1382,Z6008,Z1382,Z1382⟩,⟨(R Z2183 u108 108),Z6854,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3028 124)⟩,⟨⟨Z715,Z4530,Z715,Z715⟩,⟨(R u29 Z1554 29),Z6212,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),(R Z7516 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z4827 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1822,(R Z6502 u92 92),Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z7743,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z298,Z3886,Z298,Z298⟩,⟨(R u120 Z1236 120),Z5253,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u103 Z2012 103),Z6734,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u120 Z2873 120)⟩,⟨⟨Z542,Z4188,Z542,Z542⟩,⟨Z1416,Z6052,Z1416,Z1416⟩,⟨Z2235,(R Z6991 u92 92),Z2235,Z2235⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R u16 Z781 16),Z4652,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1592 93),Z6264,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z7556,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1124,(R (R Z4852 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1847,Z6546,Z1847,Z1847⟩,(R u120 Z2660 120)⟩,⟨⟨(R u103 Z346 103),(R (R Z3999 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1310,Z5657,Z1310,Z1310⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6808,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,(R u120 Z2890 120)⟩,⟨⟨Z563,Z4314,Z563,Z563⟩,⟨(R u93 Z1486 93),Z6092,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z7204 u92 92),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u20 Z896 20),(R (R Z4742 u8 8) u72 72),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6372,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2490 49),(R Z7587 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3533⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3821,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1155,(R (R Z4889 u8 8) u72 72),Z1155,Z1155⟩,⟨(R Z1894 u39 39),Z6588,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u120 Z2764 120)⟩,⟨⟨Z485,(R (R Z4026 u8 8) u72 72),Z485,Z485⟩,⟨(R Z1354 u92 92),Z5968,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2116 109),(R Z6833 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u62 Z2965 62)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4380,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1502 29),Z6152,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),Z7376,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R Z984 u84 84),(R (R Z4767 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1737,Z6420,Z1737,Z1737⟩,⟨(R u113 Z2517 113),(R Z7639 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z991 20),(R (R Z4773 u8 8) u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1754,Z6434,Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z7644,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3830,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1167,Z4911,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6608,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2787⟩,⟨⟨Z492,(R (R Z4031 u8 8) u72 72),Z492,Z492⟩,⟨(R Z1359 u92 92),Z5982,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2136,Z6842,Z2136,Z2136⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4427,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1508 29),Z6184,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),Z7495,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1007 20),(R (R Z4812 u8 8) u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 Z1798 103),Z6476,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2557 113),(R Z7718 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨Z1198,Z5091,Z1198,Z1198⟩,⟨Z1969,Z6680,Z1969,Z1969⟩,(R u103 Z2827 103)⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,⟨Z1400,Z6020,Z1400,Z1400⟩,⟨(R Z2188 u108 108),Z6869,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3033 124)⟩,⟨⟨Z722,Z4551,Z722,Z722⟩,⟨(R u29 Z1565 29),Z6224,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),Z7523,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3730,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R (R Z4833 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u44 Z1827 44),(R Z6516 u92 92),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2604 113),Z7775,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3978 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1260 29),Z5306,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2022 103),Z6769,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u120 Z2878 120)⟩,⟨⟨Z547,Z4207,Z547,Z547⟩,⟨Z1425,Z6062,Z1425,Z1425⟩,⟨(R Z2240 u108 108),(R Z7084 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z790 16),Z4691,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1606,Z6350,Z1606,Z1606⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7569,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,(R (R Z4861 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1856,Z6556,Z1856,Z1856⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z441 65),(R (R Z4007 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5733,Z1321,Z1321⟩,⟨(R u103 Z2061 103),Z6817,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R Z2916 u61 61)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4327,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1491 93),Z6120,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z7285,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3263⟩,⟨⟨(R Z930 u84 84),(R (R Z4751 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6392,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2499 49),Z7606,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z995 20),(R (R Z4778 u8 8) u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1760,Z6448,Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z7659,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1172,Z4981,Z1172,Z1172⟩,⟨Z1940,Z6620,Z1940,Z1940⟩,(R Z2809 u56 56)⟩,⟨⟨Z498,(R (R Z4048 u8 8) u72 72),Z498,Z498⟩,⟨Z1364,Z5990,Z1364,Z1364⟩,⟨Z2156,Z6846,Z2156,Z2156⟩,Z3011⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4475,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R Z6190 u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7503,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3323⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R u29 Z1044 29),(R (R Z4816 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),Z6484,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2576 49),(R Z7726 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,⟨(R u20 Z1202 20),Z5152,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1974,Z6688,Z1974,Z1974⟩,(R u103 Z2833 103)⟩,⟨⟨Z531,Z4119,Z531,Z531⟩,⟨(R Z1408 u92 92),Z6028,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2199 44),Z6877,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z771 u80 80),Z4587,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),Z6242,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),Z7538,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1116,(R (R Z4840 u8 8) u72 72),Z1116,Z1116⟩,⟨(R u44 Z1832 44),(R Z6528 u92 92),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2614 113),Z7795,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z3983 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1286 93),Z5474,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2027 103),(R Z6795 u92 92),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u120 Z2882 120)⟩,⟨⟨Z555,Z4219,Z555,Z555⟩,⟨(R u29 Z1471 29),Z6070,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2247 44),(R Z7107 u92 92),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4734 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1626 16),(R Z6357 u92 92),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u16 Z2455 16),Z7577,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1143,(R (R Z4869 u8 8) u72 72),Z1143,Z1143⟩,⟨(R Z1865 u108 108),Z6566,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2734⟩,⟨⟨Z465,(R (R Z4012 u8 8) u72 72),Z465,Z465⟩,⟨Z1328,Z5768,Z1328,Z1328⟩,⟨(R u120 Z2070 120),Z6824,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4334,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1495 93),Z6130,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z7320,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3274⟩,⟨⟨Z934,(R (R Z4756 u8 8) u72 72),Z934,Z934⟩,⟨Z1712,Z6404,Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z7625,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z999 20),(R (R Z4800 u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1765,Z6456,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z7676,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3855,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5005,Z1181,Z1181⟩,⟨Z1949,Z6654,Z1949,Z1949⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨Z502,Z4056,Z502,Z502⟩,⟨Z1375,Z5998,Z1375,Z1375⟩,⟨Z2179,Z6851,Z2179,Z2179⟩,(R Z3023 u60 60)⟩,⟨⟨(R u16 Z682 16),Z4516,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1534 93),Z6202,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),Z7509,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,(R Z6494 u92 92),Z1819,Z1819⟩,⟨(R u49 Z2586 49),Z7735,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3883,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5230,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u103 Z2007 103),Z6718,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u120 Z2870 120)⟩,⟨⟨Z537,Z4134,Z537,Z537⟩,⟨Z1412,Z6046,Z1412,Z1412⟩,⟨Z2230,Z6951,Z2230,Z2230⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z776,Z4604,Z776,Z776⟩,⟨(R u93 Z1583 93),(R Z6250 u92 92),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2412 109),Z7543,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1120,(R (R Z4848 u8 8) u72 72),Z1120,Z1120⟩,⟨(R u44 Z1836 44),Z6536,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2628,Z7811,Z2628,Z2628⟩⟩,⟨⟨Z343,(R (R Z3992 u8 8) u72 72),Z343,Z343⟩,⟨Z1304,Z5603,Z1304,Z1304⟩,⟨Z2041,Z6805,Z2041,Z2041⟩,(R u120 Z2886 120)⟩,⟨⟨Z560,Z4234,Z560,Z560⟩,⟨(R (R u29 Z1483 29) u61 61),Z6082,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u44 Z2260 44),(R Z7127 u92 92),(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R Z3233 u61 61)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4739 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6366,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R Z2485 u80 80),(R Z7583 u92 92),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,(R (R Z4883 u8 8) u72 72),Z1147,Z1147⟩,⟨(R Z1870 u108 108),Z6580,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u62 Z2754 62)⟩,⟨⟨Z478,(R (R Z4016 u8 8) u72 72),Z478,Z478⟩,⟨Z1333,Z5958,Z1333,Z1333⟩,⟨(R u45 Z2096 45),Z6828,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2946⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4367,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1499 93),Z6146,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),(R Z7352 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z979,(R (R Z4761 u8 8) u72 72),Z979,Z979⟩,⟨Z1734,Z6412,Z1734,Z1734⟩,⟨(R u113 Z2514 113),(R Z7634 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1003 20),(R (R Z4804 u8 8) u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1789,Z6464,Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R Z7689 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z264,Z3866,Z264,Z264⟩,⟨Z1193,Z5016,Z1193,Z1193⟩,⟨Z1963,Z6668,Z1963,Z1963⟩,(R u120 Z2820 120)⟩,⟨⟨Z506,Z4078,Z506,Z506⟩,⟨Z1383,Z6010,Z1383,Z1383⟩,⟨(R Z2184 u108 108),Z6855,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z718 u80 80),Z4531,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z6214,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2362 109),(R Z7518 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R (R Z4828 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u44 Z1823 44),(R Z6504 u92 92),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2590 49),Z7747,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3973 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u120 Z1242 120),Z5267,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u103 Z2013 103),Z6735,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u120 Z2874 120)⟩,⟨⟨Z543,Z4195,Z543,Z543⟩,⟨(R u20 Z1418 20),Z6054,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2236 u108 108),Z7008,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨(R u16 Z783 16),Z4656,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1593 93),Z6272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7559,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1127,(R (R Z4853 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1848,Z6548,Z1848,Z1848⟩,(R u124 Z2662 124)⟩,⟨⟨(R Z347 u72 72),(R (R Z4000 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1311,Z5658,Z1311,Z1311⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6810,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,(R u120 Z2891 120)⟩,⟨⟨Z564,Z4316,Z564,Z564⟩,⟨(R u93 Z1487 93),Z6100,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u44 Z2268 44) u60 60),Z7207,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3258⟩,⟨⟨Z901,(R (R Z4744 u8 8) u72 72),Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6378,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),Z7588,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3536⟩⟩,⟨⟨⟨Z176,Z3822,Z176,Z176⟩,⟨Z1158,(R (R Z4893 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6592,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u120 Z2772 120)⟩,⟨⟨Z486,(R (R Z4027 u8 8) u72 72),Z486,Z486⟩,⟨(R Z1355 u92 92),Z5974,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2121 109),(R Z6834 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4402,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z6154,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),Z7390,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R Z985 u84 84),(R (R Z4769 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1749,Z6426,Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R Z7640 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z992 20),(R (R Z4774 u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1755,Z6436,Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z7651,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3841,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1169,Z4924,Z1169,Z1169⟩,⟨Z1924,Z6610,Z1924,Z1924⟩,Z2802⟩,⟨⟨Z495,(R (R Z4032 u8 8) u72 72),Z495,Z495⟩,⟨Z1360,Z5984,Z1360,Z1360⟩,⟨(R u44 Z2150 44),Z6843,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4447,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6185,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7498,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1008 20),(R (R Z4813 u8 8) u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1799,Z6478,Z1799,Z1799⟩,⟨(R u113 Z2558 113),(R Z7719 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z282,Z3876,Z282,Z282⟩,⟨Z1199,Z5093,Z1199,Z1199⟩,⟨Z1971,Z6681,Z1971,Z1971⟩,(R u103 Z2829 103)⟩,⟨⟨Z513,Z4096,Z513,Z513⟩,⟨Z1403,Z6022,Z1403,Z1403⟩,⟨Z2189,Z6870,Z2189,Z2189⟩,(R u124 Z3034 124)⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨(R u29 Z1566 29),Z6232,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2386 45),Z7530,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3732,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1109,(R (R Z4837 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1828,(R Z6518 u92 92),Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z7789,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z3979 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1261 29),Z5433,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2024 103),Z6770,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u120 Z2879 120)⟩,⟨⟨Z548,Z4210,Z548,Z548⟩,⟨(R u20 Z1427 20),Z6064,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u44 Z2243 44),Z7087,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u62 Z3169 62)⟩,⟨⟨(R u16 Z793 16),Z4706,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1623 16),Z6352,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u44 Z2452 44),Z7572,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,(R (R Z4862 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1857,Z6560,Z1857,Z1857⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z447 65),(R (R Z4008 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z5754,Z1322,Z1322⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6818 u92 92),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u113 Z2921 113)⟩,⟨⟨Z573,Z4328,Z573,Z573⟩,⟨(R u93 Z1492 93),Z6122,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R Z7309 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3264⟩,⟨⟨(R Z931 u84 84),(R (R Z4753 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6398,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z7611,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z996 20),(R (R Z4779 u8 8) u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1761,(R Z6450 u92 92),Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z7661,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3849,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1173,Z4984,Z1173,Z1173⟩,⟨Z1943,Z6624,Z1943,Z1943⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z499,Z4052,Z499,Z499⟩,⟨Z1368,Z5992,Z1368,Z1368⟩,⟨Z2161,Z6847,Z2161,Z2161⟩,Z3016⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4494,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),(R Z6192 u92 92),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7504,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1810 103),Z6488,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2577 49),(R Z7729 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z292,Z3880,Z292,Z292⟩,⟨Z1203,Z5158,Z1203,Z1203⟩,⟨Z1975,Z6692,Z1975,Z1975⟩,(R u120 Z2867 120)⟩,⟨⟨Z533,Z4120,Z533,Z533⟩,⟨(R Z1409 u92 92),Z6032,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2209,Z6880,Z2209,Z2209⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z772 u80 80),Z4588,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z6244,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),Z7540,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3738,Z88,Z88⟩,⟨Z1117,(R (R Z4842 u8 8) u72 72),Z1117,Z1117⟩,⟨(R u44 Z1833 44),(R Z6530 u92 92),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2615 113),Z7803,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z340,(R (R Z3984 u8 8) u72 72),Z340,Z340⟩,⟨(R u93 Z1287 93),Z5591,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2028 103),Z6798,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u120 Z2883 120)⟩,⟨⟨Z556,Z4227,Z556,Z556⟩,⟨(R u29 Z1473 29),Z6072,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2249 44),Z7112,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4736 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1628,(R Z6358 u92 92),Z1628,Z1628⟩,⟨(R Z2482 u108 108),(R Z7578 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1144,(R (R Z4870 u8 8) u72 72),Z1144,Z1144⟩,⟨(R Z1866 u108 108),Z6568,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u62 Z2742 62)⟩,⟨⟨Z471,(R (R Z4013 u8 8) u72 72),Z471,Z471⟩,⟨Z1329,Z5797,Z1329,Z1329⟩,⟨(R u120 Z2073 120),Z6825,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u44 Z580 44),Z4336,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1496 93),Z6132,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z7331,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u62 Z3280 62)⟩,⟨⟨Z936,(R (R Z4757 u8 8) u72 72),Z936,Z936⟩,⟨Z1723,(R Z6406 u92 92),Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z7626,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1000 20),(R (R Z4801 u8 8) u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1786 u39 39),Z6458,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2550 113),Z7677,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3856,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,Z5006,Z1184,Z1184⟩,⟨Z1956,Z6656,Z1956,Z1956⟩,(R u120 Z2817 120)⟩,⟨⟨Z503,Z4072,Z503,Z503⟩,⟨Z1380,Z6000,Z1380,Z1380⟩,⟨Z2180,Z6852,Z2180,Z2180⟩,(R Z3024 u60 60)⟩,⟨⟨Z696,Z4519,Z696,Z696⟩,⟨(R Z1552 u126 126),Z6204,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2357 109),Z7511,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1820 44),(R Z6496 u92 92),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2587 49),Z7740,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3884,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1229,Z5251,Z1229,Z1229⟩,⟨(R u103 Z2009 103),(R Z6720 u92 92),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u120 Z2871 120)⟩,⟨⟨Z539,Z4136,Z539,Z539⟩,⟨Z1414,Z6048,Z1414,Z1414⟩,⟨Z2232,Z6958,Z2232,Z2232⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R u16 Z778 16),Z4619,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1590 93),(R Z6252 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7544,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1121,(R (R Z4849 u8 8) u72 72),Z1121,Z1121⟩,⟨(R u44 Z1838 44),Z6538,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7835,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z3994 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1307,Z5610,Z1307,Z1307⟩,⟨(R (R Z2052 u8 8) u39 39),Z6806,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u120 Z2887 120)⟩,⟨⟨Z561,Z4236,Z561,Z561⟩,⟨(R u93 Z1484 93),Z6084,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u44 Z2263 44) u60 60),Z7165,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,(R Z3234 u61 61)⟩,⟨⟨Z883,(R (R Z4740 u8 8) u72 72),Z883,Z883⟩,⟨(R Z1656 u80 80),Z6368,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7584 u92 92),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨Z1148,(R (R Z4884 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1871,Z6582,Z1871,Z1871⟩,(R Z2757 u56 56)⟩,⟨⟨Z482,(R (R Z4023 u8 8) u72 72),Z482,Z482⟩,⟨Z1342,Z5964,Z1342,Z1342⟩,⟨(R u109 Z2110 109),(R Z6829 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u62 Z2952 62)⟩,⟨⟨(R u44 Z585 44),Z4368,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1500,Z6148,Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z7361,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u120 Z3298 120)⟩,⟨⟨Z980,(R (R Z4762 u8 8) u72 72),Z980,Z980⟩,⟨Z1735,Z6416,Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R Z7637 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1004 20),(R (R Z4806 u8 8) u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1791 u39 39),Z6470,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2554 113),(R Z7696 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z1195,Z5058,Z1195,Z1195⟩,⟨Z1966,Z6672,Z1966,Z1966⟩,(R u120 (R u103 Z2821 103) 120)⟩,⟨⟨Z507,Z4079,Z507,Z507⟩,⟨Z1384,Z6012,Z1384,Z1384⟩,⟨(R Z2185 u108 108),Z6857,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z719 u80 80),Z4532,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z6216,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2364 109),(R Z7520 u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1098,(R (R Z4829 u8 8) u72 72),Z1098,Z1098⟩,⟨Z1824,(R Z6510 u92 92),Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z7761,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,(R (R Z3974 u8 8) u72 72),Z300,Z300⟩,⟨(R (R Z1248 u72 72) u84 84),Z5270,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2016 103),Z6736,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u120 Z2875 120)⟩,⟨⟨Z544,Z4196,Z544,Z544⟩,⟨Z1419,Z6056,Z1419,Z1419⟩,⟨(R Z2237 u108 108),Z7015,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R u16 Z784 16),Z4671,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1594 93),Z6274,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7560,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1132,(R (R Z4854 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1850,Z6550,Z1850,Z1850⟩,(R u124 (R u120 Z2665 120) 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z4002 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1315,Z5666,Z1315,Z1315⟩,⟨(R u103 Z2057 103),Z6812,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u120 Z2892 120)⟩,⟨⟨Z565,Z4318,Z565,Z565⟩,⟨(R u93 Z1488 93),Z6108,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2301 45),Z7214,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3259⟩,⟨⟨Z908,(R (R Z4745 u8 8) u72 72),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6380,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2493 49),Z7591,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3538⟩⟩,⟨⟨⟨Z182,Z3823,Z182,Z182⟩,⟨Z1160,(R (R Z4897 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z6596,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2773 120)⟩,⟨⟨Z488,(R (R Z4028 u8 8) u72 72),Z488,Z488⟩,⟨(R Z1356 u92 92),Z5976,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2122 109),(R Z6838 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4420,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6156,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2326 109),Z7489,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z986 u84 84),(R (R Z4770 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1750,Z6428,Z1750,Z1750⟩,⟨(R u113 Z2519 113),(R Z7641 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z993 20),(R (R Z4775 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1756,Z6440,Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z7652,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3843,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1170,Z4927,Z1170,Z1170⟩,⟨Z1936,Z6612,Z1936,Z1936⟩,Z2805⟩,⟨⟨Z496,(R (R Z4046 u8 8) u72 72),Z496,Z496⟩,⟨Z1362,(R Z5986 u92 92),Z1362,Z1362⟩,⟨(R u44 Z2151 44),Z6844,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4467,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6186,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2333 45),Z7500,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1009 20),(R (R Z4814 u8 8) u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1800,Z6480,Z1800,Z1800⟩,⟨Z2574,(R Z7722 u92 92),Z2574,Z2574⟩⟩,⟨⟨Z283,Z3877,Z283,Z283⟩,⟨Z1200,Z5120,Z1200,Z1200⟩,⟨Z1972,Z6682,Z1972,Z1972⟩,(R u103 Z2830 103)⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,⟨Z1406,Z6024,Z1406,Z1406⟩,⟨(R u44 Z2197 44),Z6873,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u16 Z729 16),Z4554,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1567 29),Z6238,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),Z7531,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R (R Z4838 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u44 Z1829 44),(R Z6520 u92 92),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2612 113),Z7790,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z3980 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1267 29),Z5434,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2025 103),Z6793,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u120 Z2880 120)⟩,⟨⟨Z550,Z4211,Z550,Z550⟩,⟨(R u20 Z1430 20),Z6066,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u44 Z2244 44),Z7089,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R u16 Z796 16),Z4708,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1624,Z6354,Z1624,Z1624⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7575,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R (R Z4863 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1860,Z6564,Z1860,Z1860⟩,(R u113 Z2720 113)⟩,⟨⟨Z455,(R (R Z4010 u8 8) u72 72),Z455,Z455⟩,⟨Z1323,Z5756,Z1323,Z1323⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6820,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u44 Z574 44),Z4332,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1493 93),(R Z6126 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z7312,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u62 Z3267 62)⟩,⟨⟨(R Z932 u84 84),(R (R Z4754 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6400,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z7618,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z997 20),(R (R Z4783 u8 8) u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1762,(R Z6452 u92 92),Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z7662,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3852,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1175,Z4996,Z1175,Z1175⟩,⟨Z1945,Z6626,Z1945,Z1945⟩,(R (R Z2812 u39 39) u56 56)⟩,⟨⟨Z500,Z4054,Z500,Z500⟩,⟨Z1369,Z5994,Z1369,Z1369⟩,⟨Z2170,Z6848,Z2170,Z2170⟩,Z3018⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4496,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z6198,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),Z7506,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,Z6490,Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R Z7731 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R u20 Z1206 20),Z5211,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1976,Z6704,Z1976,Z1976⟩,(R u120 Z2868 120)⟩,⟨⟨Z534,Z4124,Z534,Z534⟩,⟨(R Z1410 u92 92),Z6034,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2215,Z6882,Z2215,Z2215⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z773 u80 80),Z4595,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z6246,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7541,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1118,(R (R Z4843 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1834,(R Z6532 u92 92),Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z7807,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z3990 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1292 93),Z5592,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z6800,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u120 Z2884 120)⟩,⟨⟨Z557,Z4230,Z557,Z557⟩,⟨(R u29 Z1474 29),Z6078,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2253 44),Z7117,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4737 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z6360 u92 92),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7580 u92 92),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1145,(R (R Z4871 u8 8) u72 72),Z1145,Z1145⟩,⟨(R Z1868 u108 108),Z6572,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u62 Z2743 62)⟩,⟨⟨Z475,(R (R Z4014 u8 8) u72 72),Z475,Z475⟩,⟨Z1330,Z5954,Z1330,Z1330⟩,⟨Z2083,Z6826,Z2083,Z2083⟩,(R u113 Z2939 113)⟩,⟨⟨(R u44 Z581 44),Z4343,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1497 93),Z6136,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),(R Z7332 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u20 Z941 20),(R (R Z4758 u8 8) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1729,(R Z6408 u92 92),Z1729,Z1729⟩,⟨(R u113 Z2511 113),Z7629,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1001 20),(R (R Z4802 u8 8) u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1787 u39 39),Z6460,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2551 113),Z7680,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3857,Z244,Z244⟩,⟨Z1186,Z5014,Z1186,Z1186⟩,⟨Z1957,Z6660,Z1957,Z1957⟩,(R u120 Z2818 120)⟩,⟨⟨Z504,Z4074,Z504,Z504⟩,⟨Z1381,Z6006,Z1381,Z1381⟩,⟨Z2182,Z6853,Z2182,Z2182⟩,(R u124 Z3026 124)⟩,⟨⟨Z714,Z4527,Z714,Z714⟩,⟨Z1553,Z6210,Z1553,Z1553⟩,⟨(R u109 Z2359 109),(R Z7514 u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,(R (R Z4826 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1821,(R Z6500 u92 92),Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z7742,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3885,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u120 Z1231 120),Z5252,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u103 Z2010 103),Z6730,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u120 Z2872 120)⟩,⟨⟨Z541,Z4164,Z541,Z541⟩,⟨(R u20 Z1415 20),Z6050,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2233,Z6974,Z2233,Z2233⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R u16 Z780 16),Z4651,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1591 93),Z6256,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z7545,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1122,(R (R Z4850 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1845,Z6540,Z1845,Z1845⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7844,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z3998 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1309,Z5612,Z1309,Z1309⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6807 u92 92),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R u120 Z2889 120)⟩,⟨⟨Z562,Z4251,Z562,Z562⟩,⟨(R u93 Z1485 93),Z6086,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u44 Z2266 44) u60 60),Z7169,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,(R Z3235 u61 61)⟩,⟨⟨(R u20 Z894 20),(R (R Z4741 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6370,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7585 u92 92),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3531⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3820,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1154,(R (R Z4888 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u45 Z1879 45),Z6584,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u120 Z2763 120)⟩,⟨⟨Z483,(R (R Z4024 u8 8) u72 72),Z483,Z483⟩,⟨Z1353,Z5966,Z1353,Z1353⟩,⟨(R u109 Z2115 109),(R Z6831 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u62 Z2963 62)⟩,⟨⟨Z593,Z4378,Z593,Z593⟩,⟨(R u29 Z1501 29),Z6150,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z7369,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u120 Z3299 120)⟩,⟨⟨(R Z983 u84 84),(R (R Z4763 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1736,Z6418,Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R Z7638 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1005 20),(R (R Z4807 u8 8) u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z1796 103),Z6472,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),(R Z7704 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3873,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1196,Z5061,Z1196,Z1196⟩,⟨Z1967,Z6676,Z1967,Z1967⟩,(R u120 Z2822 120)⟩,⟨⟨Z509,Z4080,Z509,Z509⟩,⟨Z1385,Z6014,Z1385,Z1385⟩,⟨(R Z2186 u108 108),Z6858,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z720 u80 80),Z4534,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),Z6218,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2381 u126 126),(R Z7521 u92 92),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R Z4831 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1825,(R Z6512 u92 92),Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z7770,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z314,(R (R Z3975 u8 8) u72 72),Z314,Z314⟩,⟨Z1254,Z5293,Z1254,Z1254⟩,⟨(R u103 Z2020 103),(R Z6737 u92 92),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u120 Z2876 120)⟩,⟨⟨Z545,Z4200,Z545,Z545⟩,⟨(R u20 Z1421 20),(R Z6058 u92 92),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2238 u108 108),Z7029,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z787 16),Z4674,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1595 93),Z6280,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),Z7565,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3778,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,(R (R Z4858 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1851,Z6552,Z1851,Z1851⟩,(R u124 Z2668 124)⟩,⟨⟨Z429,(R (R Z4003 u8 8) u72 72),Z429,Z429⟩,⟨Z1316,Z5710,Z1316,Z1316⟩,⟨(R u103 Z2058 103),Z6813,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2893⟩,⟨⟨Z568,Z4319,Z568,Z568⟩,⟨(R u93 Z1489 93),Z6114,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),(R Z7247 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3260⟩,⟨⟨Z926,(R (R Z4746 u8 8) u72 72),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6382,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),Z7596,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3824,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1161,Z4908,Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z6600,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2776 120)⟩,⟨⟨Z489,(R (R Z4029 u8 8) u72 72),Z489,Z489⟩,⟨(R Z1357 u92 92),Z5978,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2128 109),Z6839,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4422,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1505 29),Z6178,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),(R Z7490 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u120 Z3310 120)⟩,⟨⟨Z988,(R (R Z4771 u8 8) u72 72),Z988,Z988⟩,⟨Z1751,Z6430,Z1751,Z1751⟩,⟨(R u113 Z2521 113),(R Z7642 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26567 ok26567)
