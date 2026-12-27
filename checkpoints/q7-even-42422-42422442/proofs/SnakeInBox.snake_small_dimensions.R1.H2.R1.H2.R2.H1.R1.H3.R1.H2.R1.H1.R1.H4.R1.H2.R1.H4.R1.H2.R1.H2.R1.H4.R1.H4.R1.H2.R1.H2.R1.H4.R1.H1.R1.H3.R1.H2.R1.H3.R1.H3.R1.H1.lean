import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s29897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 15033172032) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 16846094363) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995246) (lf 1153022669609173012) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 109962438189188) (lf 13423108168) (lf 109962438189188) (lf 109962438189188)) (node (lf 7583834153) (lf 6420241643651337650206) (lf 7583834153) (lf 7583834153)) (node (lf 15101272279) (lf 1130511268676403222) (lf 15101272279) (lf 15101272279)) (node (lf 69826975260759) (lf 1153022670817132582) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838725143) (lf 1135006070465912884) (lf 5838725143) (lf 5838725143)) (node (lf 3825655849) (lf 7527172394363048755240) (lf 3825655849) (lf 3825655849)) (node (lf 15101305049) (lf 138004548747372) (lf 15101305049) (lf 15101305049)) (lf 9445872513900345131228)) (node (node (lf 29140078370853) (lf 117658348077086) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 9298077843139431333934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960349040712) (lf 1153029265873731592) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 139651667968076) (lf 11745468587) (lf 11745468587)) (node (lf 1663119) (lf 138003205914632) (lf 1663119) (lf 1663119)) (node (lf 1974385) (lf 9076897043945958047764) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049477) (lf 711654507528044572) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 7527091324072197799966) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056403) (lf 1130533259848810532) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 1071975470918910008) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386419851398) (lf 138546787147840) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564851) (lf 7379508371979579588652) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 140754334613612) (lf 1925349) (lf 1925349)) (lf 141304359002353)) (node (node (lf 8412526040113757855906) (lf 138549740404776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1761415) (lf 9298077846437966217268) (lf 1761415) (lf 1761415)) (node (lf 8855486620552901755048) (lf 6051198665889813790732) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 711654507326717980) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 1130533258238197772) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347177) (lf 972891878788300822) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938911367) (lf 819741998096760862) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098977826827436180) (lf 6420241649148895789096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305037) (lf 1130511270958104632) (lf 15101305037) (lf 15101305037)) (node (lf 17248985305) (lf 1098997070293794896) (lf 17248985305) (lf 17248985305))) (node (node (lf 10478164980977407000588) (lf 1135024762163740739) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074909) (lf 1144008871808335916) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 972858892499451912) (lf 7315693637) (lf 7315693637)) (lf 3326211)) (node (node (lf 127005875314855) (lf 11677466670) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638143177) (lf 9371954895824997842998) (lf 15638143177) (lf 15638143177)) (node (lf 68726792429613) (lf 1153035863212032012) (lf 68726792429613) (lf 68726792429613)) (lf 3195205))) (node (node (node (lf 1122439) (lf 10940039198) (lf 1122439) (lf 1122439)) (node (lf 131403384938639) (lf 7527091322972686172188) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1130485979774369812) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 8560118002699601379364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465171) (lf 1134999476013858856) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 9371729708147047514152) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321375) (lf 1130538759554515012) (lf 15101321375) (lf 15101321375)) (node (lf 1024123) (lf 140753998905462) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140077751713934) (lf 112160655638556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 819750793988456494) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 7231871349203642138632) (lf 1892455) (lf 1892455)) (lf 3277077)) (node (node (lf 7046766631) (lf 131953475846196) (lf 7046766631) (lf 7046766631)) (node (lf 1663115) (lf 918844280784126024) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 9002686729286012026900) (lf 132507057627309) (lf 132507057627309)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 112163608428616) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132676) (lf 698140414741495816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192058031) (lf 8707745989688981749780) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9597722763) (lf 1335380) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 8855211861385427648542) (lf 3691421747) (lf 3691421747)) (node (lf 778333) (lf 1130533258909286422) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 1044953871946678310) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84023517546408279781031942) (lf 100060054945846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107974313) (lf 9298059825442386935848) (lf 101717107974313) (lf 101717107974313)) (node (lf 17248821465) (lf 17181638811) (lf 17248821465) (lf 17248821465)) (lf 1139548161054703836)) (node (node (lf 88255274414894044026257412) (lf 139648580960286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 7379517383576880857140) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282160193960348811304) (lf 1153035862943596552) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 16912449620) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 1130534357481406472) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 9076545764274534137878) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 774704907278172292) (lf 819744752848519196) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 918821190502973470) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956932425629850) (lf 140754334023716) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372058511608756486326) (lf 8707800059272789360708) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825377289) (lf 112155823800387) (lf 3825377289) (lf 3825377289)) (node (lf 1466539) (lf 8264952087519248678956) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 1130538762775740532) (lf 1990887) (lf 1990887)) (lf 141304358904033)) (node (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 100061195796534) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 7674512144379207122956) (lf 15906726091) (lf 15906726091)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 756690503600504860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898653896) (lf 1130485979371716622) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9445818464107210014928) (lf 1044953870872936470) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 783713206178758790) (lf 963859941058854942) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 7527046293573482151976) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832738461) (lf 1130533261190987832) (lf 14832738461) (lf 14832738461)) (node (lf 16443449529) (lf 8781695128555888640080) (lf 16443449529) (lf 16443449529))) (node (node (lf 10537312397) (lf 1144037459110920259) (lf 10537312397) (lf 10537312397)) (node (lf 8389107741) (lf 918828887621337132) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 7231799291609604079624) (lf 6778560549) (lf 6778560549)) (lf 3482023)) (node (node (lf 6715398561535624495238) (lf 117659421818926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912455598217) (lf 963882476215304256) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016382146554406048989228) (lf 7231790287708884205582) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3457353))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 1134992876326354972) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1540295950055694358) (lf 1130511268542185492) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 68727329169461) (lf 8560226089090658467876) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004465157) (lf 94563637682220) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968320663) (lf 7527082322370501181480) (lf 135801968320663) (lf 135801968320663)) (node (lf 2089183) (lf 140754334285892) (lf 2089183) (lf 2089183)) (node (lf 2056435) (lf 1153052362060709992) (lf 2056435) (lf 2056435))) (node (node (lf 15033680028) (lf 131951865233436) (lf 15033680028) (lf 15033680028)) (node (lf 17114325167) (lf 7896026214343152943150) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 1153012773199069192) (lf 7449927719) (lf 7449927719)) (lf 3375389)) (node (node (lf 3825541157) (lf 109963377180726) (lf 3825541157) (lf 3825541157)) (node (lf 59928820162629) (lf 963882476215369804) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 972867689397911572) (lf 139104127393965) (lf 139104127393965)) (lf 3539287)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 131954818023496) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707854107422429315212) (lf 747682759421771784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 8707800032884510294036) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155085) (lf 15033720928) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 7895990176750040891422) (lf 16308936883) (lf 16308936883)) (node (lf 1827037) (lf 140754333909014) (lf 1827037) (lf 1827037)) (node (lf 16577880279) (lf 1153052357631524902) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615985488007) (lf 1135007172595253302) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717040857256) (lf 9298077839840896450600) (lf 101717040857256) (lf 101717040857256)) (node (lf 876645) (lf 1130537662458789992) (lf 876645) (lf 876645)) (lf 14093884496544902398014)) (node (node (lf 99517145063557) (lf 100066832859176) (lf 99517145063557) (lf 99517145063557)) (node (lf 125357748953220) (lf 918833285130879028) (lf 125357748953220) (lf 125357748953220)) (node (lf 128108608430249) (lf 8707908112678497615880) (lf 128108608430249) (lf 128108608430249)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3228021) (lf 2483200005) (lf 2483200005)) (node (lf 7315234859) (lf 138552827412566) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192777) (lf 1130485979237498892) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194665) (lf 972878684648570902) (lf 7584194665) (lf 7584194665))) (node (node (lf 918828892453707908) (lf 85767544659996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322573461) (lf 8265042151815214858270) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389402717) (lf 138003206160422) (lf 8389402717) (lf 8389402717)) (node (lf 16577896633) (lf 1098997069488488516) (lf 16577896633) (lf 16577896633))) (node (node (lf 153935386148872) (lf 117658683621460) (lf 153935386148872) (lf 153935386148872)) (node (lf 2056363) (lf 819749694476828716) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 5460866824533992112136) (lf 1990819) (lf 1990819)) (lf 17248952545)) (node (node (lf 88859811120685952419553314) (lf 11543412780) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874249) (lf 9298059833138968330294) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 7674521151578461880332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 7449468967) (lf 6641602571436743295004) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 1130511268139532302) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011597586640) (lf 1153049058022850582) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10134659219) (lf 1144001175226966046) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 6715398561528040243240) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523620447) (lf 140754334187576) (lf 8523620447) (lf 8523620447)) (node (lf 15638143161) (lf 1153051260938453072) (lf 15638143161) (lf 15638143161))) (node (node (lf 1302559) (lf 86871887822876) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 9298122878036193493036) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 1153003977105915912) (lf 15638241445) (lf 15638241445)) (lf 3211529)) (node (node (lf 8486322024707295297670) (lf 139649654702126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 117653516222528) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 1153012773601722382) (lf 139104127639757) (lf 139104127639757)) (lf 3490125))) (node (node (node (lf 4899282953) (lf 12080021539) (lf 4899282953) (lf 4899282953)) (node (lf 4362461229) (lf 9298077833243826683932) (lf 4362461229) (lf 4362461229)) (node (lf 16577667287) (lf 1130533258775068692) (lf 16577667287) (lf 16577667287)) (node (lf 16443662517) (lf 1044953871812460580) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626117) (lf 98960543318068) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 9297969753449839362088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348688) (lf 1130533262801600592) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 68727329366077)) (node (node (lf 303139) (lf 94568603549726) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 95663149285422) (lf 4362575929) (lf 4362575929)) (node (lf 15638257831) (lf 8560117987306438590472) (lf 15638257831) (lf 15638257831)) (lf 3522845)) (node (node (lf 57728185999397) (lf 123157516910646) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 8855401037858544992332) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 7674593213570546450452) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3490139)))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468488) (lf 117661435084876) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1958097) (lf 1130511267736879112) (lf 1958097) (lf 1958097)) (node (lf 140203773452463) (lf 140751985082388) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9887797121270128132100) (lf 16912769148) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8929043885775664726162) (lf 7527082316872943042590) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827027) (lf 1130511269615927332) (lf 1827027) (lf 1827027)) (node (lf 17114783927) (lf 1153029269094957112) (lf 17114783927) (lf 17114783927))) (node (node (lf 819742003734659206) (lf 5637693504) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516147) (lf 9372080988917983051816) (lf 516147) (lf 516147)) (node (lf 942187) (lf 1130534364192292972) (lf 942187) (lf 942187)) (lf 9445881521099733975230)) (node (node (lf 125906229502117) (lf 11274977320) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646727) (lf 9371846808334429126708) (lf 1646727) (lf 1646727)) (node (lf 16175145161) (lf 1153051256106614792) (lf 16175145161) (lf 16175145161)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3211639) (lf 10000343173) (lf 10000343173)) (node (lf 7315234829) (lf 139653010145376) (lf 7315234829) (lf 7315234829)) (node (lf 16174948557) (lf 1130517865075179532) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107241) (lf 8560172038198548529174) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1215997189164187654) (lf 756694358199435294) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702322458773) (lf 9298077834343338311710) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820701) (lf 1130534359494672422) (lf 6241820701) (lf 6241820701)) (node (lf 16577798361) (lf 1153051260133146692) (lf 16577798361) (lf 16577798361))) (node (node (lf 1302683) (lf 138549404860500) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 918828887084367916) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 1152999579059339272) (lf 7852597349) (lf 7852597349)) (lf 3195139)) (node (node (lf 100617059377319) (lf 138550008840236) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012101) (lf 8855355989767643299894) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930637) (lf 1153022669072302092) (lf 68727060930637) (lf 68727060930637)) (lf 3506497))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 7527055294175667142684) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 1130533258372415502) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 972868789983297572) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 819747502097350696) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 7895990182247599030312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523603999) (lf 1130531062973005892) (lf 8523603999) (lf 8523603999)) (node (lf 1108019664322756792) (lf 140753059381352) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10671546511) (lf 98966515908636) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 810743596075876398) (lf 8523341879) (lf 8523341879)) (node (lf 16443547845) (lf 972867688592605192) (lf 16443547845) (lf 16443547845)) (lf 3244301)) (node (node (lf 22542605918217) (lf 112162266251316) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679563) (lf 1135024762163740736) (lf 1679563) (lf 1679563)) (node (lf 132507057823949) (lf 9076861011850404134926) (lf 132507057823949) (lf 132507057823949)) (lf 3375445))) (node (node (node (lf 109960357789828) (lf 12214362166) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583834159) (lf 6420223629252828135454) (lf 7583834159) (lf 7583834159)) (node (lf 14430134423) (lf 1130493676490096662) (lf 14430134423) (lf 14430134423)) (node (lf 16443547829) (lf 1153049058962374692) (lf 16443547829) (lf 16443547829))) (node (node (lf 98966046916740) (lf 963869282075697204) (lf 98966046916740) (lf 98966046916740)) (node (lf 35737953558581) (lf 9297978760649094119464) (lf 35737953558581) (lf 35737953558581)) (node (lf 193520556802128) (lf 140751448268880) (lf 193520556802128) (lf 193520556802128)) (lf 14020088513050138345532)) (node (node (lf 1351843) (lf 10603724830) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 1144009971319963694) (lf 680003) (lf 680003)) (node (lf 2023655) (lf 8560172030501967134728) (lf 2023655) (lf 2023655)) (lf 3490079)) (node (node (lf 7046766601) (lf 13422362688) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871749) (lf 1135039055815114836) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574827) (lf 7674674278363839266836) (lf 69826572574827) (lf 69826572574827)) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 101716168335497) (lf 16107044928) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306155323533) (lf 1130480481410842632) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194347) (lf 7674728321559367811092) (lf 16175194347) (lf 16175194347))) (node (node (lf 1006739467) (lf 13422362691) (lf 1006739467) (lf 1006739467)) (node (lf 1369155862459154472) (lf 6641602572536254922782) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14564384969) (lf 1130517865746268182) (lf 14564384969) (lf 14564384969)) (node (lf 69826975260727) (lf 972891879862042662) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838921751) (lf 1144013272338382900) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542185) (lf 900812290088566824) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305041) (lf 138004682965102) (lf 15101305041) (lf 15101305041)) (lf 1153060609606975724)) (node (node (lf 88253503491431971867082756) (lf 123155906297886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 1080959575597416494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960349040680) (lf 972891877848776712) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260709))) (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 14362001492) (lf 11611234443) (lf 11611234443)) (node (lf 1826959) (lf 1044920334828765192) (lf 1826959) (lf 1826959)) (node (lf 62129856946281) (lf 7674584207470803320854) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112710479093893) (lf 756690501989851164) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 7896026205547059920926) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 1130534359360454692) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 140751985377336) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1543675913) (lf 139646432993344) (lf 1543675913) (lf 1543675913)) (node (lf 1564843) (lf 7527082324569524437036) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 1130537662861443182) (lf 1990885) (lf 1990885)) (lf 141304359002337)) (node (node (lf 8412490009117514285188) (lf 139649252048936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1892487) (lf 9371864822732938641460) (lf 1892487) (lf 1892487)) (node (lf 1925227) (lf 6124985642184786214924) (lf 1925227) (lf 1925227)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 95119165653132) (lf 7526983236581629083676) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178579145) (lf 1130534357749841932) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 8560226081394077073430) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671480967) (lf 918823944785068062) (lf 10671480967) (lf 10671480967)) (node (lf 1098979476296204436) (lf 6641602578033813061672) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16980386013) (lf 1130517868027969592) (lf 16980386013) (lf 16980386013)) (node (lf 17248985273) (lf 1108004269548552272) (lf 17248985273) (lf 17248985273))) (node (node (lf 10478164998020038606868) (lf 1144031961552699459) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 7527172396562072010796) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 8559955857719852957704) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 100617059360903) (lf 109962840309806) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270217) (lf 9298239977124063477814) (lf 14564270217) (lf 14564270217)) (node (lf 68726792233005) (lf 1062968268711362572) (lf 68726792233005) (lf 68726792233005)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 10603749406) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 918820090991345692) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1540295950055694418) (lf 1130494775867523092) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 2007157) (lf 1153022670682914852) (lf 2007157) (lf 2007157))) (node (node (lf 3557007381) (lf 1144006675268616232) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669463) (lf 6715425583125804515368) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827031) (lf 140750642249755) (lf 1827031) (lf 1827031)) (node (lf 1040507) (lf 8781713156148537688168) (lf 1040507) (lf 1040507))) (node (node (lf 15100797085) (lf 10469670940) (lf 15100797085) (lf 15100797085)) (node (lf 12819292319) (lf 7379517380278345973806) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 7674593206973476683784) (lf 7449944167) (lf 7449944167)) (lf 3277079)) (node (node (lf 31338833174537) (lf 138550545711156) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 9298077857433082495048) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1153003977911222292) (lf 139104127590605) (lf 139104127590605)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 13422461000) (lf 128105521160357) (lf 128105521160357)) (node (lf 8117504253868195217548) (lf 1130485978969063432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 8781532965983954173972) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476770955) (lf 688195) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 9297933719155262193694) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 761939) (lf 1130534358420930582) (lf 761939) (lf 761939)) (node (lf 13798732086116386390070) (lf 140751985229862) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 100615985488019) (lf 100066497560630) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 9371846801737359360040) (lf 12416639157) (lf 12416639157)) (node (lf 17248821457) (lf 17181925592) (lf 17248821457) (lf 17248821457)) (lf 2089087)) (node (node (lf 99517413531813) (lf 94569274638376) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358017413317) (lf 7527091336166825705524) (lf 125358017413317) (lf 125358017413317)) (node (lf 13282160193960214593576) (lf 1044953869933412360) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 17046683732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 1130537656016338952) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211049) (lf 1153012774138593302) (lf 7584211049) (lf 7584211049))) (node (node (lf 918820095354028164) (lf 819740898585133084) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740197) (lf 86867056263198) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810525) (lf 1130504672680280102) (lf 1810525) (lf 1810525)) (node (lf 17249001717) (lf 1153035866970128452) (lf 17249001717) (lf 17249001717))) (node (node (lf 1261038683465875464) (lf 1008918477656555596) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1466523) (lf 8855247897879028072492) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 140754334679156) (lf 1892515) (lf 1892515)) (lf 17249050865)) (node (node (lf 30239724216359) (lf 11543248940) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 1135007169977516086) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 972858892767887372) (lf 15906726059) (lf 15906726059)) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129753983254668) (lf 7379454319987958022172) (lf 129753983254668) (lf 129753983254668)) (node (lf 1728595) (lf 1130493675953225742) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587536) (lf 1098997066401480726) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1204243) (lf 1080950779504255006) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 8855211866882985787432) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353181) (lf 1130534360702631992) (lf 16980353181) (lf 16980353181)) (node (lf 17248887001) (lf 1153049061915164752) (lf 17248887001) (lf 17248887001))) (node (node (lf 14832345237) (lf 1144046255204073539) (lf 14832345237) (lf 14832345237)) (node (lf 1564735) (lf 8855355984270085161004) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 7674521149379438624776) (lf 15906709733) (lf 15906709733)) (lf 3514795)) (node (node (lf 8486322024707362447522) (lf 123156980039726) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668906181) (lf 1080976068271767616) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091627) (lf 7674512145478718750734) (lf 139104396091627) (lf 139104396091627)) (lf 3260747))) (node (node (node (lf 1237127) (lf 11543273516) (lf 1237127) (lf 1237127)) (node (lf 1071961176664227982) (lf 918820091528314908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564384979) (lf 1130517865612050452) (lf 14564384979) (lf 14564384979)) (node (lf 13724936101522781798452) (lf 8781587017975575740452) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46732801187861) (lf 1144009973803499566) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 810740297540993064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826975) (lf 118761215713360) (lf 1826975) (lf 1826975)) (node (lf 2056427) (lf 9076870070726705397868) (lf 2056427) (lf 2056427))) (node (node (lf 15033680028) (lf 138548935098396) (lf 15033680028) (lf 15033680028)) (node (lf 17114325151) (lf 9297978763947629002798) (lf 17114325151) (lf 17114325151)) (node (lf 7986798631) (lf 7231952413996934955016) (lf 7986798631) (lf 7986798631)) (lf 3391773)) (node (node (lf 2751766537) (lf 112162400469046) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 1080976068271833164) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167116) (lf 8560027921910960783380) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468516) (lf 138551887888456) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8707854109071898083468) (lf 1130494775062216712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 1153035863748902932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42333143932939) (lf 15033172035) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282388627) (lf 8855220868584682405918) (lf 12282388627) (lf 12282388627)) (node (lf 1810643) (lf 747687708499165220) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 7674728341350577111096) (lf 16577880247) (lf 16577880247))) (node (node (lf 118208171532423) (lf 1135007169977540662) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 1134999473396285480) (lf 499763) (lf 499763)) (node (lf 827459) (lf 1130538761970434152) (lf 827459) (lf 827459)) (lf 14093884496544365527102)) (node (node (lf 125906229469349) (lf 11274813480) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358017388676) (lf 1135006070465888308) (lf 125358017388676) (lf 125358017388676)) (node (lf 16175145189) (lf 9003056017858387312648) (lf 16175145189) (lf 16175145189)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 139652339056726) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513271052884082760) (lf 1130493675819008012) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7584194641) (lf 1153022669743390742) (lf 7584194641) (lf 7584194641))) (node (node (lf 1171471) (lf 963856087936163868) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 918821191039942686) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321693) (lf 1044926383417786406) (lf 6510321693) (lf 6510321693)) (node (lf 17249001705) (lf 140751985475652) (lf 17249001705) (lf 17249001705))) (node (node (lf 237595) (lf 117653516222531) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 7527091331768779194412) (lf 2056347) (lf 2056347)) (node (lf 1089999768121016482) (lf 7231754255613330292744) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 1157564759124345056)) (node (node (lf 88859811084653856798556166) (lf 117659287601196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077006856) (lf 9371846809433940754486) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1941613) (lf 972859992279531532) (lf 1941613) (lf 1941613)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 7449468943) (lf 7527046286976412385308) (lf 7449468943) (lf 7449468943)) (node (lf 16309182611) (lf 1130517865209397262) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 9076861016248450646038) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 774711497837576227) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 783718698434543656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338079) (lf 1130517868833275972) (lf 6510338079) (lf 6510338079)) (node (lf 1153056760913527000) (lf 1153052360450097232) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10551816850382935736334) (lf 92369446043676) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 9298239971626505338924) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 6125057697579801018376) (lf 16443613413) (lf 16443613413)) (lf 3293449)) (node (node (lf 1384489) (lf 100067638165556) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 131948912214080) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127639725) (lf 972878684111699982) (lf 139104127639725) (lf 139104127639725)) (lf 3539277))) (node (node (node (lf 9740205152082650513412) (lf 12080930868) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583686701) (lf 9371864809538799108124) (lf 7583686701) (lf 7583686701)) (node (lf 14564384919) (lf 1130534358286712852) (lf 14564384919) (lf 14564384919)) (node (lf 139104664576181) (lf 1062968270321975332) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733704834072708) (lf 918833285130780707) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 9371756729744811786280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556818524) (lf 1130534362313244752) (lf 193520556818524) (lf 193520556818524)) (lf 14020088513050675347548)) (node (node (lf 319523) (lf 95668115193886) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 963865983540789294) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 1153022668803866632) (lf 16577847527) (lf 16577847527)) (lf 3359007)) (node (node (lf 57727112224777) (lf 131953610063926) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 9298122895628379537484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 972868788909555732) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539291)))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 1044936279962452104) (lf 123158993305676) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1712271) (lf 1130517864806744072) (lf 1712271) (lf 1712271)) (node (lf 16040911023) (lf 8707908119275567382548) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049483) (lf 16912449603) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 8855247890182446678046) (lf 1482805) (lf 1482805)) (node (lf 1827019) (lf 138003206144036) (lf 1827019) (lf 1827019)) (node (lf 16577781975) (lf 972891881070002232) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191810515078) (lf 117658683621440) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516123) (lf 7379481350381815316524) (lf 516123) (lf 516123)) (node (lf 942147) (lf 1130537662727225452) (lf 942147) (lf 942147)) (lf 9445881521099197104318)) (node (node (lf 125905692565637) (lf 117659019165736) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909065) (lf 918833285667848244) (lf 15503909065) (lf 15503909065)) (node (lf 16175145129) (lf 1153052355618258952) (lf 16175145129) (lf 16175145129)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 138554572243056) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206729) (lf 118757658820620) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363565) (lf 8781532967083465801750) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96217938911371) (lf 783713201077731358) (lf 96217938911371) (lf 96217938911371)) (node (lf 828761849185206420) (lf 1080950779504394270) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389369933) (lf 1130537658029604902) (lf 8389369933) (lf 8389369933)) (node (lf 16577798329) (lf 1044953874765250640) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269907) (lf 139648916504660) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 963864884029161516) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 6789068426640514777096) (lf 7047258181) (lf 7047258181)) (lf 3219847)) (node (node (lf 96218610196615) (lf 139649520484396) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490495625) (lf 9298077847537477845046) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 972885281047347212) (lf 68727060930605) (lf 68727060930605)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 8855220867485170778140) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879364) (lf 1130534357884059662) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880275) (lf 8560036937906308562980) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 92369916002344) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 8264925063722461151272) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321431) (lf 1130533261996294212) (lf 15101321431) (lf 15101321431)) (node (lf 1153056760108089528) (lf 1108015265201700972) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 12819095703) (lf 100066027552796) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 7896017207143898185774) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813)) (lf 3162383)) (node (node (lf 57727112241189) (lf 12080283700) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 1144031961552699456) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 1153052356020912142) (lf 132507057823917) (lf 132507057823917)) (lf 3391829))) (node (node (node (lf 900812293645844612) (lf 1335360) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362444841) (lf 7527028273677414498334) (lf 4362444841) (lf 4362444841)) (node (lf 16577716439) (lf 1130494776001740822) (lf 16577716439) (lf 16577716439)) (node (lf 139104664461493) (lf 9076861023945032040484) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966516703364) (lf 1008905283517022260) (lf 98966516703364) (lf 98966516703364)) (node (lf 3825655861) (lf 900812289283194920) (lf 3825655861) (lf 3825655861)) (node (lf 15101321425) (lf 140754334384208) (lf 15101321425) (lf 15101321425)) (lf 114852565098911132447113276)) (node (node (lf 1368227) (lf 109961766567966) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 7527172397661583638574) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 8707745983091911983112) (lf 16577781927) (lf 16577781927)) (lf 3522847)) (node (node (lf 57728185999369) (lf 13690830912) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871693) (lf 1144052852273938516) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 972878684514353172) (lf 69826572574767) (lf 69826572574767)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 286725) (lf 286725)) (node (lf 128105521160359) (lf 16912449600) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629957) (lf 1130481580922486792) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192090799) (lf 972885281584218132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5033271307) (lf 13691543628) (lf 5033271307) (lf 5033271307)) (node (lf 1369155863667130408) (lf 6715389548831227346974) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 15101272265) (lf 138003206029334) (lf 15101272265) (lf 15101272265)) (node (lf 69826975162455) (lf 8560226090190170095654) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 30238650327047) (lf 1144013269854871604) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362543157) (lf 8265042157312772997160) (lf 4362543157) (lf 4362543157)) (node (lf 17248821469) (lf 138005085618292) (lf 17248821469) (lf 17248821469)) (lf 1153060609606975708)) (node (node (lf 88255274378863047984037892) (lf 131951999451166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 8855401021365870575662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807456308923179341512744) (lf 8560226073697495678984) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 15033172052) (lf 15772000427) (lf 15772000427)) (node (lf 1958031) (lf 1130531058946473992) (lf 1958031) (lf 1958031)) (node (lf 62129856946257) (lf 9076536757075279380502) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552835717) (lf 810737553593761820) (lf 112711552835717) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 9297978755151535980574) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056395) (lf 1130537657895387172) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 9076861034940148318264) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3825393685) (lf 918844286085726280) (lf 3825393685) (lf 3825393685)) (node (lf 1564827) (lf 810742496564248620) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 1130538762373087342) (lf 1876131) (lf 1876131)) (lf 17249067249)) (node (node (lf 8412526037914533249156) (lf 95669054717996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503908999) (lf 900819985864589366) (lf 15503908999) (lf 15503908999)) (node (lf 7449976939) (lf 6789068428839538032652) (lf 7449976939) (lf 7449976939)) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 129753983303844) (lf 6641584557038233780252) (lf 129753983303844) (lf 129753983303844)) (node (lf 132506252353741) (lf 1130537656284774412) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347153) (lf 8707800033984021921814) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11745222791) (lf 89620801552414) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 774711499179786280) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 138003206307896) (lf 15101304989) (lf 15101304989)) (node (lf 16443580633) (lf 140751985573968) (lf 16443580633) (lf 16443580633))) (node (node (lf 10478164998020038606860) (lf 1135030262339436640) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 8855337969871575646252) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 1153002877594271752) (lf 7852564549) (lf 7852564549)) (lf 3416479)) (node (node (lf 127005875364007) (lf 112161863598126) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012041) (lf 1144024264971190336) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630630988) (lf 140751985016844) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 11274616867) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 963856087936139292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1540282755446358038) (lf 1130504671472320532) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 68727329415253) (lf 7674728330355460833316) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5704491029) (lf 900814494413422636) (lf 5704491029) (lf 5704491029)) (node (lf 100617327796375) (lf 810740296198815784) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587351) (lf 140750642962500) (lf 17114587351) (lf 17114587351)) (node (lf 2072827) (lf 9076861061328427384936) (lf 2072827) (lf 2072827))) (node (node (lf 1294492) (lf 117658213859356) (lf 1294492) (lf 1294492)) (node (lf 17114325175) (lf 7527091332868290822190) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 972868788104249352) (lf 7986815079) (lf 7986815079)) (lf 3408153)) (node (node (lf 57728185999399) (lf 139650057355316) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 9371954905720602493000) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 7231862348601457147924) (lf 139104127590573) (lf 139104127590573)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 117661166649416) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707800064226900869260) (lf 738675560167014408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735727) (lf 972891878654083092) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11476787339) (lf 14362001443) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 6715398556030482104350) (lf 12282405043) (lf 12282405043)) (node (lf 778323) (lf 1130537656955863062) (lf 778323) (lf 778323)) (node (lf 13798700558169410289718) (lf 1153049059096592422) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532435) (lf 100061195821110) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639145) (lf 918826688598081576) (lf 12416639145) (lf 12416639145)) (node (lf 9445746397716005191888) (lf 1130533264412213352) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 69826975227999)) (node (node (lf 95119098552453) (lf 95668786282536) (lf 95119098552453) (lf 95119098552453)) (node (lf 112163609419908) (lf 9371765743541136310324) (lf 112163609419908) (lf 112163609419908)) (node (lf 16175145191) (lf 1062968268442927112) (lf 16175145191) (lf 16175145191)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3178869) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 1130538755527983112) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211025) (lf 7231952421693516349462) (lf 7584211025) (lf 7584211025))) (node (node (lf 918828891447050372) (lf 89620667170844) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 1080950779504230430) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321749) (lf 1130511269750145062) (lf 6510321749) (lf 6510321749)) (node (lf 16577896681) (lf 1044953873959944260) (lf 16577896681) (lf 16577896681))) (node (node (lf 153935386165268) (lf 1080976068271767587) (lf 153935386165268) (lf 153935386165268)) (node (lf 2056371) (lf 9297969755648862617644) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 140753998405750) (lf 1990891) (lf 1990891)) (lf 17249050849)) (node (node (lf 30239724199943) (lf 109962706092076) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120437257) (lf 1144014369366474806) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 8559955859918876213260) (lf 16040943819) (lf 16040943819)) (lf 3506491))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 7527028272577902870556) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1130494775464869902) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837136) (lf 140751985098774) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1543675923) (lf 1134996726899245086) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 9297933724652820332584) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826911) (lf 1130537659237564472) (lf 1826911) (lf 1826911)) (node (lf 17248886969) (lf 8781713142954398154832) (lf 17248886969) (lf 17248886969))) (node (node (lf 14832345229) (lf 1144052854756982908) (lf 14832345229) (lf 14832345229)) (node (lf 4362592311) (lf 9298077842039919706156) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 972859992011096072) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 131953073193006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502109321) (lf 1135019264605519936) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 8559955861018387841038) (lf 132507057873101) (lf 132507057873101)) (lf 3375437))) (node (node (node (lf 1368199) (lf 11678277678) (lf 1368199) (lf 1368199)) (node (lf 8781505959233624260750) (lf 7896125283639350624284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 138003206012948) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724904574675183108148) (lf 9076734923155465437220) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980840616371454885892) (lf 819754099167117364) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925158) (lf 8264952085320225423400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587295) (lf 138003206504528) (lf 17114587295) (lf 17114587295)) (node (lf 2072701) (lf 9076897092324469669996) (lf 2072701) (lf 2072701))) (node (node (lf 1835166) (lf 139648446742556) (lf 1835166) (lf 1835166)) (node (lf 1144019320927797406) (lf 9371765740242601426990) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16040927463) (lf 7674674271766769500168) (lf 16040927463) (lf 16040927463)) (lf 3440925)) (node (node (lf 7046766629) (lf 12214501430) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162573) (lf 1135019264605585484) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 9002749779680795328532) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 139651399532616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712331) (lf 1130504670667014152) (lf 1712331) (lf 1712331)) (node (lf 16040943791) (lf 1044953870738718740) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217805837) (lf 16107462768) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 9297942726354516951070) (lf 16308953267) (lf 16308953267)) (node (lf 1810635) (lf 1130494776941264932) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 972885284000137272) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782210711) (lf 1144014369366499382) (lf 118209782210711) (lf 118209782210711)) (node (lf 499739) (lf 9298122875837170237480) (lf 499739) (lf 499739)) (node (lf 876647) (lf 140753058881640) (lf 876647) (lf 876647)) (lf 9445881521099734106334)) (node (node (lf 125905424130181) (lf 109962437656616) (lf 125905424130181) (lf 125905424130181)) (node (lf 1761481) (lf 8265042163909842763828) (lf 1761481) (lf 1761481)) (node (lf 15638241481) (lf 1153049057083326472) (lf 15638241481) (lf 15638241481)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 131956428636256) (lf 3020201997) (lf 3020201997)) (node (lf 14027432137) (lf 1130494775330652172) (lf 14027432137) (lf 14027432137)) (node (lf 7584161873) (lf 7674728322658879438870) (lf 7584161873) (lf 7584161873))) (node (node (lf 9961448981879698046982) (lf 1134996726765027356) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 7896125284738862252062) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241820749) (lf 1130531060959739942) (lf 6241820749) (lf 6241820749)) (node (lf 17249001689) (lf 1153049061109858372) (lf 17249001689) (lf 17249001689))) (node (node (lf 253979) (lf 123156241842260) (lf 253979) (lf 253979)) (node (lf 1126004372394033306) (lf 819749695819005996) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1876069) (lf 972854494452875272) (lf 1876069) (lf 1876069)) (lf 3162371)) (node (node (lf 88859811120682653817520134) (lf 123156845821996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 918834385179476022) (lf 14027399365) (lf 14027399365)) (node (lf 68726792478797) (lf 7674584201973245181964) (lf 68726792478797) (lf 68726792478797)) (lf 3408193))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 25841409253391) (lf 6715398554930970476572) (lf 25841409253391) (lf 25841409253391)) (node (lf 133055269986450) (lf 138003205963790) (lf 133055269986450) (lf 133055269986450)) (node (lf 16577896691) (lf 6789149506826970382372) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 774711505823563816) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 7379481348182792060968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604055) (lf 118760409694235) (lf 8523604055) (lf 8523604055)) (node (lf 1153056760913526968) (lf 1062977069904658536) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10551960982613777399830) (lf 94568469331996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 9372080991117006307372) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 6789140484234552836104) (lf 15906676933) (lf 15906676933)) (lf 3326217)) (node (node (lf 2751782949) (lf 12080119860) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 138546787287104) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 972891878251429902) (lf 130307900154029) (lf 130307900154029)) (lf 3244369))) (node (node (node (lf 110512261111943) (lf 12080144436) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362461225) (lf 1144000075715477532) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415255) (lf 1130537656821645332) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 140751985213476) (lf 16980549861) (lf 16980549861))) (node (node (lf 85771907383428) (lf 98966985932852) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 819747495453573160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348688) (lf 1130537660848177232) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675347516)) (node (node (lf 352291) (lf 98966650126366) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1080959575597252654) (lf 565315) (lf 565315)) (node (lf 1958119) (lf 7674728314962298044424) (lf 1958119) (lf 1958119)) (lf 3408159)) (node (node (lf 3825541129) (lf 138550679928886) (lf 3825541129) (lf 3825541129)) (node (lf 114912724082885) (lf 9371909871923351961676) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 9002758786880050085908) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3195245) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 131955086458956) (lf 3154485291) (lf 3154485291)) (node (lf 16040730767) (lf 118756382826504) (lf 16040730767) (lf 16040730767)) (node (lf 17114718383) (lf 1153049057888632852) (lf 17114718383) (lf 17114718383))) (node (node (lf 112710479093899) (lf 17046986878) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 819741997895434270) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056415) (lf 1044925283906158628) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 8560226100085774745656) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870386419851410) (lf 117653516083264) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1007679) (lf 7895990184446622285868) (lf 1007679) (lf 1007679)) (node (lf 106994141370981130044981282) (lf 1108015261108060268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9408965512754617893054)) (node (node (lf 125906229436549) (lf 123156577386536) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430052487) (lf 7896125296833490157620) (lf 14430052487) (lf 14430052487)) (node (lf 132506789159081) (lf 1153055654153191432) (lf 132506789159081) (lf 132506789159081)) (lf 3277107))) (node (node (node (lf 13221568645) (lf 3277175) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 139654083887216) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948553) (lf 138003205947404) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363561) (lf 9076680872263355498518) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671480971) (lf 810737553727979550) (lf 10671480971) (lf 10671480971)) (node (lf 1098979476296319140) (lf 1134993975838146590) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241755165) (lf 1130538757541249062) (lf 6241755165) (lf 6241755165)) (node (lf 16577667257) (lf 1062968273274765392) (lf 16577667257) (lf 16577667257))) (node (node (lf 1269899) (lf 139646433132611) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 1080958476085624876) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 7231790284410349322248) (lf 7047258149) (lf 7047258149)) (lf 3293443)) (node (node (lf 127005338443943) (lf 98967723868206) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335817) (lf 9371864823832450269238) (lf 14564335817) (lf 14564335817)) (node (lf 62129722466349) (lf 972891878117212172) (lf 62129722466349) (lf 62129722466349)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (node (lf 105015105872015) (lf 7527082315773431414812) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544200348022960848916) (lf 1130538755930636302) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880243) (lf 1153012775078117412) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 918826688060915747) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 8855220874082240544808) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843423) (lf 1130534361507938372) (lf 1843423) (lf 1843423)) (node (lf 1153055660596461752) (lf 140753327816812) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12819095695) (lf 10469507100) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 8855247898978539700270) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 1153011673687425032) (lf 15369543845) (lf 15369543845)) (lf 3211535)) (node (node (lf 3825541159) (lf 117659824472116) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 1135039055815114816) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 7674521155976508391444) (lf 139104396091597) (lf 139104396091597)) (lf 3424597))) (node (node (node (lf 900812293645844612) (lf 548928) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583670313) (lf 8855193846986918133790) (lf 7583670313) (lf 7583670313)) (node (lf 16577650839) (lf 1130504671606538262) (lf 16577650839) (lf 16577650839)) (node (lf 1135041812513980596) (lf 972878685722312742) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 1008905279020490804) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 92364614402088) (lf 35737953558569) (lf 35737953558569)) (node (lf 17248821471) (lf 127557845606504) (lf 17248821471) (lf 17248821471)) (lf 141304224719085)) (node (node (lf 1400995) (lf 112160789856286) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 918829987132964910) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892519) (lf 8781532959386884407304) (lf 1892519) (lf 1892519)) (lf 3178789)) (node (node (lf 101716168335525) (lf 688192) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510062301381) (lf 9298239994716249522262) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438324271) (lf 8560117993903508357140) (lf 69826438324271) (lf 69826438324271)) (lf 3473761))))) (node (node (node (node (node (lf 548871) (lf 3195235) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 17046683712) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 1130484879457419272) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 8560172037099036901396) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 13690830915) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 774706002963824670) (lf 1466419) (lf 1466419)) (node (lf 123159866687688) (lf 1130531059885998102) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162423) (lf 1153035864956862502) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 47832447049751) (lf 100066497396790) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543145) (lf 8855337967672552390696) (lf 4362543145) (lf 4362543145)) (node (lf 15101272273) (lf 138005219836022) (lf 15101272273) (lf 15101272273)) (lf 1153060609606910172)) (node (node (lf 88255274414891845003001860) (lf 138549069316126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 9298122879135705120814) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282128667113555558440) (lf 9002947931467330224136) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 16107044948) (lf 11745452171) (lf 11745452171)) (node (lf 1071978771065159822) (lf 1130533257969762312) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584211053) (lf 7231871356900223533078) (lf 7584211053) (lf 7584211053))) (node (node (lf 112711552966797) (lf 810733699330375708) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 9371765731446508404766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1663131) (lf 1130538757407031332) (lf 1663131) (lf 1663131)) (node (lf 140204310192311) (lf 972891881875308612) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3825393673) (lf 112155823800355) (lf 3825393673) (lf 3825393673)) (node (lf 2056383) (lf 7896017206044386557996) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 140754334629998) (lf 1925351) (lf 1925351)) (lf 17249067233)) (node (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200129670) (lf 918834384642506806) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040960235) (lf 7231790286609372577804) (lf 16040960235) (lf 16040960235)) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303820) (lf 6715371533333206204444) (lf 129753983303820) (lf 129753983303820)) (node (lf 132506252353737) (lf 140754333827084) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314385) (lf 1153035863883120662) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11745353871) (lf 86867056287774) (lf 11745353871) (lf 11745353871)) (node (lf 31339772796951) (lf 7379472340983537303592) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980353229) (lf 1130531062167699512) (lf 16980353229) (lf 16980353229)) (node (lf 16443580601) (lf 8707908152260916215888) (lf 16443580601) (lf 16443580601))) (node (node (lf 85837127663780156267462668) (lf 1135030259721961539) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 9298059827641410191404) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 6789077433839769534472) (lf 7852564517) (lf 7852564517)) (lf 3449251)) (node (node (lf 127005338427527) (lf 11677630510) (lf 127005338427527) (lf 127005338427527)) (node (lf 119311039013061) (lf 112155823800384) (lf 119311039013061) (lf 119311039013061)) (node (lf 110016824881924623630630956) (lf 9076861010750892507148) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342661))) (node (node (node (lf 1171591) (lf 11275624488) (lf 1171591) (lf 1171591)) (node (lf 1071952929991475342) (lf 1080949679992602652) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248672278) (lf 882786895388696596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329415221) (lf 972891879727824932) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5704687637) (lf 918828892922937388) (lf 5704687637) (lf 5704687637)) (node (lf 105015642742935) (lf 7379508369780556333096) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038111) (lf 140750642700356) (lf 14967038111) (lf 14967038111)) (node (lf 2089211) (lf 1153051262549065832) (lf 2089211) (lf 2089211))) (node (node (lf 15033680028) (lf 123155772080156) (lf 15033680028) (lf 15033680028)) (node (lf 12819226783) (lf 819750795330633774) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535)) (lf 3424537)) (node (node (lf 57727112241161) (lf 12214337590) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 9298239987019668127816) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 7674584206371291693076) (lf 130307497500845) (lf 130307497500845)) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 123158724870216) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854109071898132620) (lf 1130493675550572552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 8560226080294565445652) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 14362001475) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 7527055295275178770462) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608356753915930) (lf 1130538756467507222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 9076861025044543668262) (lf 17114783987) (lf 17114783987))) (node (node (lf 118209782145171) (lf 963870381587324982) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622761) (lf 8855355982071061905448) (lf 12416622761) (lf 12416622761)) (node (lf 843877) (lf 1130534363923857512) (lf 843877) (lf 843877)) (lf 69826975227967)) (node (node (lf 125905692598437) (lf 98967321215016) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878649892996) (lf 900818886352961588) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257833) (lf 140751984984072) (lf 15638257833) (lf 15638257833)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 3020251173) (lf 131955757547606) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192781) (lf 140754333794312) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 7674674279463350894614) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828892453707914) (lf 89620667334684) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322573477) (lf 1134993975837982750) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321741) (lf 1130517866820010022) (lf 6510321741) (lf 6510321741)) (node (lf 16577896665) (lf 1062968272469459012) (lf 16577896665) (lf 16577896665))) (node (node (lf 153935386165256) (lf 1144026466477916236) (lf 153935386165256) (lf 153935386165256)) (node (lf 1400987) (lf 9371756731943835041836) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 140754334695542) (lf 1925283) (lf 1925283)) (lf 141304224686305)) (node (node (lf 88858040197222780681601030) (lf 112161729380396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 8265042165009354391606) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 8707529812508821061644) (lf 16040943787) (lf 16040943787)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 3154436111) (lf 756690504942682140) (lf 3154436111) (lf 3154436111)) (node (lf 16309215443) (lf 1130504671069667342) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731804368) (lf 8707908120375079010326) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3422724115) (lf 1144003926154002462) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258007) (lf 6641611585233067819048) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338135) (lf 1130538758749208632) (lf 6510338135) (lf 6510338135)) (node (lf 17248755897) (lf 9076861048134287851600) (lf 17248755897) (lf 17248755897))) (node (node (lf 990878240020267148) (lf 1144052852273938499) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 8855401020266358947884) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 8559964864919107715080) (lf 15638241477) (lf 15638241477)) (lf 3178761)) (node (node (lf 8486322021408760414342) (lf 138550143057966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119311039013001) (lf 1144026463994478656) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057873069) (lf 7674584203072756809742) (lf 132507057873069) (lf 132507057873069)) (lf 3391821))) (node (node (node (lf 1122313) (lf 11677491246) (lf 1122313) (lf 1122313)) (node (lf 3154485289) (lf 8855355975473992138780) (lf 3154485289) (lf 3154485289)) (node (lf 14967054551) (lf 1130531059751780372) (lf 14967054551) (lf 14967054551)) (node (lf 16980549875) (lf 1153035864822644772) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626131) (lf 98966985769012) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 8855247895680004816936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 1130531063778312272) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 1153056760375722092) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1835164) (lf 92369580261406) (lf 1835164) (lf 1835164)) (node (lf 4362592313) (lf 918829986595995694) (lf 4362592313) (lf 4362592313)) (node (lf 1908967) (lf 972878683709046792) (lf 1908967) (lf 1908967)) (lf 3490077)) (node (node (lf 31338833158153) (lf 117659958689846) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625468997) (lf 1144026463994544204) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855504637150434525356) (lf 7231871355800711905300) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 13690896460) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1827025) (lf 882780298318929928) (lf 1827025) (lf 1827025)) (node (lf 17114718439) (lf 1062968269248233492) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887652997285959254020) (lf 16107044931) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308920467) (lf 7379508364282998194206) (lf 16308920467) (lf 16308920467)) (node (lf 2056413) (lf 1130504672546062372) (lf 2056413) (lf 2056413)) (node (lf 17114783959) (lf 8560172056890246201400) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782145159) (lf 10939433024) (lf 118209782145159) (lf 118209782145159)) (node (lf 1007677) (lf 9298167911833444024360) (lf 1007677) (lf 1007677)) (node (lf 843843) (lf 140754334580840) (lf 843843) (lf 843843)) (lf 9445881521099734106302)) (node (node (lf 99517413499013) (lf 112161460944936) (lf 99517413499013) (lf 99517413499013)) (node (lf 1892553) (lf 9298059832039456702516) (lf 1892553) (lf 1892553)) (node (lf 15638241449) (lf 9076861008551869251592) (lf 15638241449) (lf 15638241449)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3162487) (lf 9463472261) (lf 9463472261)) (node (lf 7315234853) (lf 138553498501216) (lf 7315234853) (lf 7315234853)) (node (lf 15101206733) (lf 1130511268005314572) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510992464) (lf 972885281718435862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1215988393071165446) (lf 1144000075715338268) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 134702591025301) (lf 8855355976573503766558) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369941) (lf 1130533259983028262) (lf 8389369941) (lf 8389369941)) (node (lf 17249001657) (lf 9076861041537218084932) (lf 17249001657) (lf 17249001657))) (node (node (lf 1286299) (lf 131948912214083) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 7896026213243641315372) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 7231763262812585050120) (lf 7315726437) (lf 7315726437)) (lf 3187075)) (node (node (lf 88859811120685952352403462) (lf 131952938975276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 7896125297933001785398) (lf 14564270277) (lf 14564270277)) (node (lf 68726792478765) (lf 972867688861040652) (lf 68726792478765) (lf 68726792478765)) (lf 3440961))) (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 783712101364776988) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 1130531059349127182) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 7674593222366639472676) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 783718705078321192) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 7527055300772736909352) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6376054815) (lf 138003206406212) (lf 6376054815) (lf 6376054815)) (node (lf 1153056760913395896) (lf 1099005866923688040) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10551960982613777399822) (lf 95667980976156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 7527082325669036064814) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 7674584199774221926408) (lf 15906676901) (lf 15906676901)) (lf 3178765)) (node (node (lf 31338833174565) (lf 109963242962996) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328511995280900106) (lf 1080981565829988416) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104396091621) (lf 140751985033230) (lf 139104396091621) (lf 139104396091621)) (lf 3293521))) (node (node (node (lf 92368171745412) (lf 12215148598) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583686697) (lf 9372080982320913285148) (lf 7583686697) (lf 7583686697)) (node (lf 16577650899) (lf 140754333892628) (lf 16577650899) (lf 16577650899)) (node (lf 16980549813) (lf 8781695104366632828964) (lf 16980549813) (lf 16980549813))) (node (node (lf 98966516703378) (lf 963869287243235380) (lf 98966516703378) (lf 98966516703378)) (node (lf 1515577) (lf 7379517376979811090472) (lf 1515577) (lf 1515577)) (node (lf 193520556818512) (lf 1130538760359821392) (lf 193520556818512) (lf 193520556818512)) (lf 14020088513050675216444)) (node (node (lf 417827) (lf 100066161770526) (lf 417827) (lf 417827)) (node (lf 614467) (lf 1135002771931004974) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 972885280778911752) (lf 16040911015) (lf 16040911015)) (lf 3440927)) (node (node (lf 7046897705) (lf 139650191573046) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323595) (lf 9298239989218691383372) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 7231952420594004721684) (lf 1957999) (lf 1957999)) (lf 3375457)))) (node (node (node (node (lf 729663413244969092) (lf 3244397) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 90068884478223274941366282) (lf 138552156323916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958091) (lf 118757658787848) (lf 1958091) (lf 1958091)) (node (lf 9372026984762366017710) (lf 9076861015148939018260) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552835723) (lf 17046683715) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 7379517371482252951582) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728715) (lf 1130531060825522212) (lf 1728715) (lf 1728715)) (node (lf 16577650871) (lf 1153035866164822072) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 138549404860480) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 810742495222071340) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892581) (lf 1130538762238869612) (lf 1892581) (lf 1892581)) (lf 17249067261)) (node (node (lf 6641602578041397330052) (lf 131952670539816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1892567) (lf 8855355988668131672116) (lf 1892567) (lf 1892567)) (node (lf 15638012073) (lf 5460875833932270125068) (lf 15638012073) (lf 15638012073)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 139654889193596) (lf 130303739125901) (lf 130303739125901)) (node (lf 16175079633) (lf 1130531059214909452) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363537) (lf 1153029266813255702) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11745222795) (lf 819744752982736926) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319124) (lf 9298239963929923944478) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369885) (lf 140754334040102) (lf 8389369885) (lf 8389369885)) (node (lf 17248985321) (lf 1071975472529522768) (lf 17248985321) (lf 17248985321))) (node (node (lf 1286173) (lf 1135024764781297750) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1135001672419377196) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 7674512142180183867400) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 100616656707719) (lf 100067235512366) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399305) (lf 1080963973643927606) (lf 14027399305) (lf 14027399305)) (node (lf 68726792429645) (lf 8707800028486463782924) (lf 68726792429645) (lf 68726792429645)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746023) (lf 819740898383806492) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308438262509879316) (lf 140754333843470) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16309182643) (lf 7674674287159932289060) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 1080956277062172707) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 9297942731852075089960) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114603743) (lf 1130537660042870852) (lf 17114603743) (lf 17114603743)) (node (lf 2056315) (lf 140753462034542) (lf 2056315) (lf 2056315))) (node (node (lf 14966579343) (lf 109961632350236) (lf 14966579343) (lf 14966579343)) (node (lf 8523341855) (lf 9371756733043346669614) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041038983332) (lf 6789149491433807593480) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244303)) (node (node (lf 2751782921) (lf 123157382692916) (lf 2751782921) (lf 2751782921)) (node (lf 1925323) (lf 1144046255204073536) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 972859992816402452) (lf 139104396091565) (lf 139104396091565)) (lf 3539285))) (node (node (node (lf 109962438189190) (lf 13422362659) (lf 109962438189190) (lf 109962438189190)) (node (lf 7583834157) (lf 9371702681051725103134) (lf 7583834157) (lf 7583834157)) (node (lf 9076798002144061571222) (lf 882787994900324374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 8560118003799113007142) (lf 2023543) (lf 2023543))) (node (node (lf 3691241495) (lf 1135006073083625524) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 963862685005905960) (lf 4362543159) (lf 4362543159)) (node (lf 123709890961617) (lf 138004280311912) (lf 123709890961617) (lf 123709890961617)) (lf 139104664527069)) (node (node (lf 1466531) (lf 10603888670) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 7896125293534955274286) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908841) (lf 9002893888271801679880) (lf 1908841) (lf 1908841)) (lf 3195173)) (node (node (lf 92919941079177) (lf 14362001472) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 138002668584987) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291503) (lf 9002839851673342902292) (lf 69826438291503) (lf 69826438291503)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p29897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108c254506180d611f41d3505f808e0e427c9c4d11f2541760a8905b827e059240ec843103941662a284590cd9415e01e807ca0ab21043ad5053847215041f8902ca0a31e241414fb982e63ee2827c03900f941360ac811aa09740fc6f35049807a01e23d4c8530f520c7a7d9c5970a6539967d98e64a08f1374286504583a601fa821c45915d541060bd8f3ea07f00e403c503d8ebe02e281dc69f05e140e6107807ea06f00e403b5035806e01da7dcc1b3050a1e267dc8788a06700dc03c5031859206d2815c043205540be1ec84269f9f05cc7e7502d8b4a172238bc5a50e2d3fe60a48164878315bc1e08ff8a057101c1c7502988ee12a2813c4e3095140960a4803f0155408e34785329cd3408c7344807877216823e2c843100e14720e7c17b039d1cfe39f87c4905b1a344168837908220da811ce670d9639ba810c17300a63f3e2b58fcea03f0b840e7501d8a9e0e4280dc76b0ee91f0611483348ea31d443e0501588e640527c5c5711f1540660a4803f016140168028792a02f002c00a80f4a02b049c711500f8016005480750138d9e39ba808c52d0c3d403e0a480f4a01b09440d94fb187763ec2805c5591f65402601f81491fa5401e1688ff2a00b1ec440d8582a007009c0118db48ea71fd43a9500180ba01f27ffc57905e701841d342f185e20c841794fdf806e3f7a7d1c1711f453fce0b98ff29ffb00ec030807c8f1b047c0078078816b02d43afc78d10761d7a7fdc5291ff311cc1d34ff7801e002c08c4ff58016046a7f9c56700b206d279fc06d1e7d3e16274860b0e293d261b48f48972704845c98347163d048619e833706722cb208ec121002a0472345c6991f0917d62b285390ca616044088841106e1a2a2f8c1790082067a290c5f50a4217c27f8c55d034d3fbe04480a883a30d8c1b381d09fdb0d841754feb81a2046a7f4c51f0a42187a7f3cebf1d76188c75e4fe58f62206a0c2c171005a08ec0c24fe381a203e27f0c08901913f7e04480ac9fbb13041c94fdb90b61ebe18f87bd0f5d3f6616a88570f4b20fc3d24fd78aba0e4a7eac2450496088c0554fd3811202aa417c843105d3f460be8223003d3f3e16581b49f9b005c2994fcb8f0620ce41388329f930a3419a4fc7808e03d27e2c17b0aee14ca7e1c7bb0e9d11b606c846d08a91dfe039877f0ea3210c3a84fc1902a1e6e41d879a9f7f16147dec1b31f771eec40847d78fea1f5a7dcc8410f2d3ede420874e9f6b116c42587dd907e1f727d9c3cd1f6300f41c848478a661ba432d84a8831305c43c281888e8b211c3a287f909e53ebe19d837287030dd41c04fad85962bda7d5c17103091bd637086f49f53017403c46f38dc21bca7d2c6e91f493e9e1ba853b07560e023acc7590f013e9632b84a89f470a7429e8031030d02c606880f4815f13b41b5871a801b02bc00680b09f4304d41ab80ff02a93e7e1a385c30df13e763ff88010f713e6e2d380f69f3312b42784f9788ce1d1c3bb4707898e1c1a07dc3df0dd613a4308871b064616c207bc6e50e0a1c1c32a85530a65020607b800f01f501fe040800b00fd3e5602e807e8e77011c1c6473980121cec39c4f9389ea1c4c7c8c8510fed1d9e41f87669f1f0da438e4f8d8a9e0e2a7c5c17b05be08140e74f898c56158c2c44f878a7a06127c2c365000d3e0e0b684c502c93e0614a83349eff15bc1d34f7d851a0bb27bcc1591ef203227bdc04701f13de600c811a9eef14240b6414f826e053a38ec6e70e393dd60bc8049003d3dce28f8f71872610d41c84f6f8aaa10141c948358442090a411c84110451cfe39f8834882f105420b847909513db67b188129ed71574024838e9ed31fd43e24f67829612a27b2c159023200640644f6390861dfa7b0c473077a0e9a3c3c0d306691d0e3a18786811f04f40474f5f89820f6421b840a855f0abc2ad86590cf93d660c6801e9e9f106c7ac47739e9e1dca7aec5f704d13d6e2ab85ee9eb310641344f578af6073a7aac17b03a13d4e06881189ea3031c1344f4f90a61fda7a6c0c71e9708841344f399e7213d27a4c6e709d2187438d4f4782f615f40e8475990761d623b0c8270ec1207e41d881e9e8b13042054f438dca1c1a7a0c8430f813cfe2be81ce9e7b1fdc3f0c8530fc13cee3b587f89e733bec3fc47e790021f9a3a3c7470fc91e163e287f50f093cde26384109de7167c1e947bf8f4220fc3b647178a3a3bcc3df40078dce1c5a000c007000214ec1c085871e6b1f0442188129e6709e44e14f318b4e17b2797c7a1107e212a796c22104c93cae3a5884c9e5302442d98f1e90530d7c54f47498e9220a2787c3451e1d3c9e42888449e4b0bd4791c32904d93c860be817f06693c7e11082469e3b3c1c5084f1b8dca17a43844f018dc23c02781c34d1e053c6678283729e2f1ed43b5c8490ed53c560c58242968f0cf419c8b469e271ed43cfc8490f3d3c4622684669e1f12fc2dd86f89e1b0a34785c22106693c2609984bf02853c1e13f89ac9e0b3bec3da4f0385120b52780c4bf0ded3bfe2ac8390900b1df43ddc8410f111d363a687ba8e6f1cdc402851c9dfb034400f4efb9092211a77cc7b31def214c3b94ef590b21de6400877890a3214c4284ef3908220123b7c85110a61eca3a5c74b0edd3bc609984b30676050a27cc3db081113de27c848909ed) (ReplayFast.packedGroup 6 0x43460e781cd034a3c340d150cf8aba0692866c2711391432e1918246a19315740d150c7878a01fa862c4191dd5430e01a853d0b0a204c7a08f6307023eac1f1822d1fbd43062128eeaa10b159c84250bf87520edc1de8eb71d9e18a47b250bd85be397c85b90408827159c0f381b2881b103424a8412a177178432550b982f615f485b90b91ea920fe130883ea173007c08580c8a16f06e4063811c9f0f3e1c78150b586c60bba859c6a908a6197406e47c38cde14ca11fc3eb1e061f0c3ea86350865022e11f85ab011542c627987350ff114462888600a15f101c1c950ad8af6073240bc68d0fda205a855c2290a6542a624c849f084d429e0e890a0a14b037400f460184a61802851c5270bd5428627581608117022c115509f9e6a160284ec4ef02d9426e0308076a1330fa47d34fbd9f7a10ca84bc3d9081142561b28334a12713bc0b3509180ba01da847c4c30e0142362aa85eaa1171dac77850898a6e18bc2c050878aaa0e4a79fc0591e7d421629d86350b0a20443dd8f78a107052404050818cb6115283fc4c10811418629c85869e0700bc78150578c6a162a829c5450705412e3ae80b8a08b13ac1b18160a053093c0d950198a9e0e3a3afc24f0ebd4056109807e9ff700f47f9c06100f13fc614780dc9faf0a4c06e4fbf87b2102a7dec7d50f85162e2c5850f0b113e8e40885809f3f15548354f8f80c23dfa7c5c4ed02c10f761ee808e9e4b0d847924f879e6a3d927c2cf650a7600cc4098f4107053de602b824f0ace06ca7b2c53b0b093c3e2ba83a69cef18d43168e769e070fac7d348538dba195436d48498a72162a421c555071d21062cb86b90d8a1984299475f81721d7c0d9483f8aee073241ec57d074d20ee25984f28f1b018c3c6482b8ace3efa413c5372051203e2b38fbc901b159c80c43cb8796415a405c0491fad20260318f649003018c7bc47ff8c4e414a3fac1711f0d1fce3708f9e828704cc0a14153826a054a0abc13502ad1bee37086fa830705c40c1418782e2061a0a2c1330289051e0998146828304cc0a0437f86ea0dfa1c2c37507091fbe17c8f0282ab04d40aa41b782e606da0d7c173035d06ce0b981b2836305cc0d847118dc61c423dec6e11e1d1bde37086f68df31b8437c47138dc61c4a3bdc7bd0ef51dc63de87708fa320043ff47b190021f423a0c7b10e811cf63fa873c8f9320ac3e447a1907e1e8239ac8490e690c7e424831e8f9f21243e7479590a61e523d1c8530f450a2e413828a8fdb209c41e47d590761f5210fc843043d002642080088a3b203c28e47eb901a14723e5c80b0a391eae404851c891f1fcc247479d8fde123a3cac7eb091d1cd63f6848e87af1f2c1eb431f8f560c7a145c79d0515087e3ca821e80131cd4004473d8e7a00223a0c74100113dde29685ec9ec301ac7fd41d182f607427abc1791fe106162a181849e8f1b9c7c247078dca1c1a78dc1f11f453c060358f6081bb04ec06e46618dd21982115c17d04551c5637387148e331b9c38c471b8dce1c6a0e6c17b0399072e0bd81ca834f05e40d341a582f206920d0c1790341068e0bc81a2839305ec0e445b18dd616c2382c6e50e091c0e37287028e031b94380429982fe0a620cfc179033d058609c81608e131b943844e6f86923c02736c0691ead39ae2748f8e9cd315e48304e6780d23e2a057c6e7015d397e0368f469caf131c78d4e2388020e3a3adc32906460bb2084c75b1c46395c3ad81090afa017472f83a69ccb194c3364e238eb6388c72bc3c31ccd388e72b875b208a39a42b381730eb6042402e8e671cca11cc1d3878d0aea0b147118e6a9cbf11cc7334e2384a218ac80281b09bcf080c6e747ad8caa1aa20dac56702e640540da41098eb6388c084805f0f5a397c0928de7207e399c1e1875a9037125421347f18c1e192a3d6c75b1cce042410183c300fd04267118e570212399a3c9c6230b011d8e247831f0f5a1fc2084c75b00b2018473483c320ea39b416881e11fe61e4c3c787b1104e206c3b1907f1cde412c066810902a23dda83fce6903c21d6c1e18e6500c2159c23083a70aea39ac83ec62b0b0541ee01e83bb00f941e6307864e9f7f07847df5077840601fa83ac3c308e23ffa839c5a70bd540ae2aa902a9e1b0d8478647ad90021eb2838c7b10f2540a60fb90289e7f079479f506f87ba103a836c2db066939963ad8e690a6a14ec7324fbd83c205cc7c482511f7941ae1ec840ea0d3016c03c4fbf82e609443158fbe9f773eec2c25031807a0f34800501983ca3f3c80acfbb0b0d3d5e0bd82e91ead3f960bd8fe4a0271fe43edc8490fb540361ef85eaa0073e9425480d908a93ee60b9825703650e0e1ba83829f6f05cc0da4f3f82e6159c8184003800601ca6e7c17b1e7d36d605f801e8eb7399c809875a9aaf05cc806475b9cce355c72f90151cbe399c7db8d571cd207e409381291c46379c03580d11fd6047c0a8836302b2373c0278fb9074e0ea480c8db52006020c039875b016d3ee66e78e5f1cd215842bc857d0aea0bb472b8e6b04d60a34127862b159e0c147dc47e5891e1f9441f87ee9e7f0b7c79f50678a76158c80fc62b0b093f962bd901e9f6f39a42bf901304351d6e7db875a8eab3f943aa4f8f8c3a3e3a814c6310b0911ee23d9028a0cb1e4c28e87b1101d0f0603583c0a0c7)) (q (ReplayFast.packedGroup 6 0x450634b8e6aa27f019c1d347f3895e3ce43f9513d83720bc289dc7292267183489951398cfe0bb289bc1b90eb6099289ac4df0e4e44ce1b4871aa263114406e41c980ca0722897ce69107a0bb288bd117109544b62fd912b86be1364389512985120b4a893c3e1011d44962ab81a2a203037c88050118a52404232ec4bb0df108be11782a487a319741e84f5d81663d72891c557034144862ad85570e11447e25d87f2a23b19a4797511b8e5a446633b8704a22f1f7422f47eb83863fb239ec73d0fd5173e2ed85cf0a6544561a987108fcf0d0c33486f688cf1f9c23351138bf61c4a888c28d057d443e2aa8390837f06fc17547b18f620fca797c3431e5e1bda886c7a50eed43f626190fca21715dc0e540f78ae603da884c8510e251f7e3b887dea1fb1cbc87e51078486155c0d2510583160af2881c39f0a65440633182bea1fb177c7a150f980d63d4a875cef502ad436604885b3048d434607181429e5f3cbc15450c5858242fe1948244a1731a24388412b8eca04aa3f3c7e710b11ec63d8884ca16f156c0d047658ed61d92829c045033d40f607e867f05dd407e0dc82629fc315248624f8f878a3e3a403c54f100d3bf60318efc8ec711343b143d181a60a6211fc23f084a0f42777c6350b093bae26f87189dcb11648294edb8aba0f1c711483f80ca20fa767c29b030d3ade3aa85869d4b01040d14183853a060a11fc23f1dca3a9411f90eb1dc939ee10081a48cb3196414c4dd98aba01248684d9780d20b7c0e743f58ea60fd23a7c0450ab60ae40d2423f87a210643a7823f1b2e376402781f91cf63adc01480730ea6206482b8ece9cf708fc6cb8dd9009e39ea747c043071939ee3a7823f1b2e07e473d80730ea6206486c858a9cf708fc6cb8021004e39ec2ae8edb1ca70edc1c84e1f8ab20e4a3a7c3d1047e1d3c6cb4dc78a7a431268fc7531032162a3c6c79b05051d3e1d884191d9d162629e85630c56436c86243f58046013c03943d1a1f20f443a9881907ea3bac7778ee50ac61e342c4451183fa373a1e8c5111ca60fd41e88dc71dd63bbc77285630f1a08fc6cb874f009a014c0278e8f1bb2106c76786291f0e3adc76d8d1d88e60edc41e474f87ea08fc6cb83d11b8e008c3c680728a230fd411f8d9707a2371c011878d00a201cc3a9881907ea3bac7778ee50ac61e3487c858887fb1574024839087eb0ff41fa8e5287fb0f446e38eef1dca08fc6cb83b11d9e3b6c7758f010afa106c7478dd900a6095c041903d21fd0fd61d48eef1dca08fc6cb83b11d9e3b6c1d78eb71a3e34740918e1f0a0e1cec24383f507fa11be237846b09510f467778ee5047e365c28883a907620ebc7678eb700860f42288ceef1dca144473d853d1dd6158c3c68fe10e9e1d4c40c901e9fc308fc6cb804d00a2014c0278e531d1e37647778ee50f1a3bac0ac8fe10836192c315899f14220e5485b474fa1fa1e3411f80731b2d144687e878d047e365c85c8dd9009e01cc85c8dd91dd63bbc77285630f1a1d3c3a98823103218ac2888584a173010404490fd1dd63bbc772841b1d9e18a403385630f1a08fc6cb864b133e28441ca8edb217e20643a9807300a2014c72990b91d1d43fe12b8412a1fb08fc6cb8027005239ec75b855d21f63bac7778ee51d9e18a43258a11076e3b6a87dc3b51c4543e67778ee50c563baa87bc507090d3bfe0238efe9c47010c71150d38402434a831c42120c5355e2b48d569d4b3a943688edaa1eb0acc0d250f3853e43ca875c23f1b2e049c87550c18ad2008c86050f38a8e061a878c3db0b6143be14682eea1cb010c80e50c184ae3f0e0398fc303651e3686090e51dca08fc6cb81df03ea07ac7478ea51cf6399c022878d1ca543ae72983c11db5439611f81f91b2d43862be81cca18308fc6cb90c103d639ea860c23f1b2e438475290c103be3a3a870c23f03ea365a860c1d3047e365c0fc8ee50aa2399c0d28e5305661e360918e1e847f3b6c11f8061078640ca1e8c401071908fe1e881d30f1a3a941018e8f047e394c02c820f1dca159c1048e7b1b8e00b411a87f50efa1eec81490e0a0630f0c03e43d1a1ca01fa11fcdc71db643048188eb721d60ea41e783d11d9e08fc77250ed8faa10ca875cdc700fe43063c68ea503a6082410782031cf63b94747853d046a43143be87810f761e6c7bc8dd908363b3c31a90c1050543a61c08f350b09431601682351f551e363c68eef1dc93bb602c82c91f6d1e368628e8f03ba3b6c2b383c321b23bb42c188110f763de48748dd900b210947298eeb08e609440d882c50f193bb676d853b0a723adc8058eeca1d3159c7bc90e1836643046ec50c59db60f0c87081ff1cf6431414e8e1f21c7017c81f50c59dde3b940fb90c500be01e2870d0e100be413c70f90e305420a747768e7b0076439e2ad81a4a1c7017c7778ee503ee01f4862c03d00763adc8628e7a9ddf3b6c3658eeea1c33b6c87190e10d8a3b92870cedb21c6402c75b829b00be07dc86290e11cf5431629d8035030e3d8c86c88130b16160c1d585632189438e02f82f721c60b0c81f90e587863b6a871c05f21c300ec0ff8076a1bf0a341b082ee9f830a0c7e0858aa1bb15440d150db9ec6204c2c247c78f8e1d0c0c350d98c6a18ac862d0c51d9d430612890c0a1af00ec03c50d58076092a869c5710aa2) (ReplayFast.packedGroup 6 0x3c400f4f8588b23e1293bc455095149d605e801ea4e713a438c432f86520cbc855527186520af2937c0bb003d49b614886608e7f1cfc019526b857a0afc02281a2a4d30da47a6526787be16c2932c28f003d498e264814ea4c33044160525f8cc60b02350c6a50d4149760dd80c104cd42ae79090ab0669496e21e860b0b321c9432752598e4a47ea92bc2910669495614882c08d3b1a741605253866a3c841128532a4a346dc7d0524f80860e4a926c019023d196e32d8532a497029c0b75249811a08aa155c2ab0669491e276836b0e39186630c8532a48b0aac12446a18d4214ca921c7251e91490611290f0a47f1a64735523d869a3c6291dc74d06e548e621a906aa46f029c1235235814e3c7a919c363066948c608384d702a919762dc865ca45f064c10d522d8a661a4c0e282eca4570a34882469d86520922332c6650f891a4e349869d0a6548a630186070a6542d614690b4a44f10f4327522589c6109a911c199242b088412246058c0a18242994f938dc63e4a8d1c057234546ee2b391baa2e30cf48b84f8787563e1a842c3ab2109430602b90c0a2b715648ad511386ba444a61ec3d918791e4e2b18792a41f14e48c951d58a8e4752868c34121a1060e01881828b1307b42c4504d80c6413287fc05321fd40a602b9028851705dc145421f82ea087a1ebc37707ad45d61a29174a417136490a50b986b242e2904c4dd241d47d626e9208a3e70d248fa51ef89d247ca8e0c4c123dd45be03091c09dcb132c8b741a18ab606823f3c4b70fcd201e2b78806806700cc7724e53808e394a73dc5511cf534760358d1c9ef307847bc51d989d6482a158c55723b1034e15880d2a3af15648eb50c980924322910c4cb0e0920f6036883c9eaf01247ab521f8dca04dc38485e30ba212a42278532a43b12bc21784f4a2eb12f48ba521b897a0dcc78b9174a4333dac815824282af13644228ef710a2055c90bc253225548561af8710a2030d2425f876b1df6050c8808e6ea42712dc072834902853fb60dc8feca173135485c521189be0d9438c520f87b210dc213444589821114286515b871613248ad520d89b23bdc4288155059a1c42905c367018e05827cfc4d109e530f67cf840a9077133c41d460d8c1a1c940574c3b987a30ec2545045822a4112904c4c1086e14327cbcf9702a9481e21384950a19481626b810102a920a61ac8828a40713cc7c88710a03f0d8480f520189da0dac38c51ff9f3a13d28fec6770e0547ee30580aea17f42fc15e51f9861e47de0c590bf220947d625f8144a3e7185c34a8714a3e310fc32651ef87b210dc20751ed828a1dc442786f8a3d710fc28651e9808e443a8f3c5e90e0d47963088532a3c710e483551e18ce214ca811c6952045477e0778fd0a3bb062c10d51db84f228427c5c36b1f1547660208241034d0b661fc840509510b5e16c831905ad034e06986588827014c20951c1877e47028ebc04707251e4e29b8792a3ab0a8c0c351d388b20a8c575518780d6461a7ddcfbb036506d616481b48f8f152401a87c6a3a30bbc72f47c79dca0a8c3e351cf806a15247d540c980ce03228e6c42504c5472e2f580a50bd9472607380e512b1471e0bc8041003d42be2aa8043215d4716029882aa387204c2c5519587c6416629d83809e730ed48ca4c9d876a3272659cf390df132761ff8f6a98470c2c08e4c118082470a606cc11181a308a649c6a705e91cfe39f90589823304465981d9193930460f381f31925303660881db1819470e2ab82410345470601b807aa37f04ec09e817b00da007a3bfc549006a1dfc7d551bd89b2055a8ddc53703ce16128dcc4bf06921be28dbcef906e5438603690e0a0a309448288d56a36b0f9c3ca518f8a9616823c2c0350a921e147f0475f80ae1d7a1e4c555007a0f248c747858f0a0e028d9cf631026160a3c6cdc70f1a1e028d8ca0912be02544d651af8c1e0992064c32f064a04f409c80c9235b109413251ab826e04e40b451a9848614828d3c50d234b1b1438251a38ad21d7a3acc759234226ac1398a02a34309c413c89b68eb326944e6827f138102663ac8098a33f20140d946c78d8e1c128c8c5552321467629685f2a33707e42c5519984e226b26e3c1ed1b8d465e2d38fc4a32b15548c751938aca161a8c8c3ff07150f1e2aa83c7231f0ffc1c7518d859623b28c5c5270be546261658ae2a30f04ec09c8473023546167de8380a3070fc41d783809ed30e043a88072904320847b48380a3031d54039517f826e04e40b2517d87da26ba3c4c2510ad2014c1418789036545ee23882eea2f304f409c80c8a2ef0d441b950db83da436c3fa4dd98afa01b46ec41a1856a06828bac095028945ce2e685d90a6545c62588f190df145be3958f42a2db139c34f811508fd45ae39584cb0e0a3d0c337867aa2d30d34169837322cf1e943db45ad8dd616b4254516582fa05ec1315163896643428b0c10d0226007a8afc4d10dc604cc2598734a2bb089c134467b8bae172c29946738ce619ec2994bdb899e13445ed515b8ab23bfc1c891598146053a24dc49f093611fa8abc1570ee71dcc2795155887240ba8a9c3d9082145460dc8266a29f113422f514d89963d0a8a5c52d0cf945262ad81a6a28f1874133514586d209ae34b84e50e31099e135832304cd450e39286971e8d))) (q (q (ReplayFast.packedGroup 6 0x45a29e5c019001e02aa7aecef710a23d72797c669096e039c79753c9868619729e3d3a31e561f9a784c3491e114f16182931f21a13c2642a885b1e1248ea9e1c17902f6084a20ec41d21411efe07587bea7830634052824aa77f00dc05553bd820603a295ec34d06a62f027edc4c725791d061098741043108ce1198fdaa57b178c33a87008f870d9495e4707898e1c1c38285d10bc61f0a9ddc56f0a654ee626385dd23c54ede38f92d6a76b06e479253b38c3a09929d8c59f043149ce1b29272a75f4d2c3b651498e4a4b5a784c3491e1108be3b4876d0f521e841174fd983724dfa3a0c03b229103a61ac86891fb242e2070c0e101d21d029d6c55103494eae77b8851207a0ca47ae53a9822244ba9d3c6630dad4e9625f90d0a7470d0425c80eb02854e8625f80eb22394e7e8ec8e6d26fd4e763b587b526c30d341b94f29869212fc3b58efb1e513d761af8f5ca4630d5c9184f29a3e63ca437c510d86ce4d82867c049219d3c263b58efb1e120a8473742d5820e135c16a910d02a94e6e3d087768f7f1efc15450e78082439a9ccc01b002202aa30cc1ed03d635c2309c6130c314b6e9c792db015949860a49260a72f0e54224539586ce3d449bf81bd065d02c60589370a7270afc02282bca7230524752538f8026002c056520d86b248343b4538d89b20d7c0aa51bd86be46f29c5c7710fd14e269b8803b05754e1e1b98ef925991d767b1875ca70b13b406391d907b218747358427086a39a29c1c227013a0f729bfc0c726fd4e062fb80b304cd4dfe3078266a6fb04443f5537b8aa617b29bcc0f1033a0b0a9bbd2a30e254dd61139126a6e705f40bd8264a6b736d49ad50eba2560d7c26c90eaa6e30aec9a181a2a6df10e4325536d8aae17b29b5c1bd04cd4da614686790ce248b23e0c6eb0f814d9e30a861b0a654d9629385eca6c70444085801ea6c3031c8ec9359a6b201a4131535f857e4d7615e804501614d6e133915d0386007a167c35909b2482c1678154a4af1ba492b535984d2098c2bb81cea6af0dac276871d08fa3e2a07bc4cb229a03dc2d380aea6ab19dc38f9220a2b313248ac5353a06e40d40a7535188a212a2955c0f125554d3e2cf8078a69b1ddc9a5c76702594d260bc817f05794d1e33180df229d440e21383df22054b3e1b192ce925724ac00f534589aa1a2485c844d0206119a752d3431d4a0aea81ec4d906be3bdc428903ca6870aec2ad82bea6830d8c176533f80d6047a990c3d90872109c3019320837f0d8c0df5233851a48ca99ec67724414c1626b9304a67712ec2dc86faa6730af42ab926aa66f035407a5335898e17743845333803203d2031c06302314cc602d8076a65f1a64177532d8b321b72995cf051cdd4ca633c867124514c9e2759154a64b166c32853238aa6153432453218872109c303853322e61564204528181364a0400f531f9e2e0dca7cbc4d71f2d1d963b28130a63712e498d531d89720cec98dc0e50285071e893861b003e071c13640f7a40203dc05753198482053a7e6cfcd1ea94c5e072914ea62b0e4c405804304854c4e07e91d8a623065c96852df832e4b7a987c5770c3d1846274871b0e32184435052a18cfe03f4950530d8136023a73fc1f503f2077c73f530b86923c22984c44f0d2219c493653078b9e499e9338532a60b11347cb529f86be136494f912aa60736540f68d5c9deb0d7c77a53019ad207846ca52ff851a0baa962c34925894bf60918c76a3db0d2425f91eca5f749d485052f9982a07dc61252f78d7e0b0a97ac0f505754bce06f82baa5e313a48f791e50e354bbe26b835f2172041c94f412b869204ac78452ed855a0cd2975c84d0e96484a974ce811ad207bc72e52e7832e03c415d52e59d4639340938d8ea5c70a3434c82eca5c3017408f50d98692436216bc7a505ad4b7e01b82429deb08841318f2d016617dc77a91bca5bb066485f52db801e047a96cc05f039d3bd677a912a837f04440df52d78d32480296ac4d522254b4e1108f509e170d9c78552238bb6488a7a8c3671ea14b460508242a59f1a7c08a82eea577138c1b286a725754b3626c8fa09f471a0c34387371f454b2e05384c920d54b26392928ca5670a3494a8f0d0dd24aca963c34d05fe0dca962cf091cde497e06f925e9f973f2c33652c3851e034415d52c186520b0295fc33d0ded4af6353871ca577182c38e52b98cee4ade39592209ea3183c7a852b58bbe1cac8fe52b3851a3c341b086eb24594a3e2b986a8a3c34a3c8f082c2a563062c12552af8ce21b62956c3d9082248e41fe42298452499a955c19105754aa633f8e6aa51b182c94652a78e423d22952c5dd0e0d467e02c919ea54748ec42d52a1a4164a7e77a8154a07b482c81e8154a53713ac307929aa53b124c24f8410a537031c8aa529982fe4992948c35325213d768958f5d237949a630e9268a1b33bec3b584bf220247cc37c832921b14a5e375822506694a560cc867905794a4e2fb864aa5232114427920d247549ce34c9272a4c7029c931528f833219e4161528d89d21c6a945c663220949d60619274a513062c2d98663217d4a1e2cd818b04254a1677d86f89b6b03146da528382760a3c785527f897e0d2493f8142a4df0304937515981e24562940c21300be086a93fcf2b1cdd49f622190baa4f701a40e6527981de) (ReplayFast.packedGroup 6 0x48bc9338219017a4e543079460a72b51548b2859b2856086c9179267017a51ac338946d1ea20cc49ca546da8c20862a35c21b032208649cfd39f28c151762689114a73f49741b3915d2875499e2758139087a0f4c325880b083e180c99484c9108e1b628b2d42324ce515431f80bd273e1b041378f5104ce47641b3916522ba0ca40349279057d4e7e05e92670c7e191ca2a826f273e3d4413391d904520d9c8b2915d0db25174194806926d2047c93c800f26e1519688a871115ea0d545695267a8aa51942c986bf0c7a49ac1489266a8d3505c4c9546786420af2a32c7f104dd442e88581cd06c604448505463852248a2a30ce5f208a20f2a2ed04520815156187945528b9517e344899aa8bb0c2c18780bd2082099c137545b8032003c056543d82f250f2a2bc4cb0e1102f621280bca8ab183c13752f986a63e4a930c17902fa090a919c3b10b11486e1d78ea69edf04e49194423868a486a05ec4ef017a05b2210d2f903ea07e466340bd884613bc05e84390bc20726965816e817b106c0ac80c3017a108c21084ef28aa192ca14926123ba13bc0b7942902b2057406180bd018e0724a2b945b1ede1b04a2c5261861e1b0c0b7945728b64a64930824302fa3a82a2dc0f10142012aa2cce591ce2360c7538ebb075e235aa2bc1791822065c75054558d9a1afc32090bf032e3dbaa29c0430721514619d8144a89f360c72081231c1950f60be8244a87312bc2568bc696fb12bc2568b7c952b447c54a542da85a25ba2e6c5570be5108e21084ef084610e41ec816f02da4564264943d0c96030c8ac80bd253205640ae80c7099210e42e6910f24923efc93281490942037493a8179287e0aea8c5ca2108562852211c41b08453a8693c92991d41108ea1c830f0b3613bc0b681590186031c39584230432192c8c58f54a4cf16342c986bf0c8249ac0bf832924cd42b62be91728393072485690eea89b12bc2568a169b7f08dc11a8dbe9ce339c44ca544b9ed60e2c39d8559058551260938e40a88f15342a882bca88b503c4fd4e8983be07e4744543d8c824074204543989de50e2957c4b1095a2f5293ec33915153dbe0b680c3255d108e0b6815d02de0c3c14682ef25561aac9574421a4fa1674187821b0326064410c8065285610f4325917f09de108421183971ede1b04957d43d02dd3dbe1e98f6f101617348b98847255d480e4dd89d104e2281a5b5c4b3095e12b4535469d80921a7252ac4d1240613cc1ae83590ff22dac8808a54a88713449014e7f9cfe510c0f081f71abd510e73f8d6703ba35c2a20c4c7081149de1479276a33b148c8ce543f8d860b02a1ac5d70bba0e4a93ed27d284549de196829124ed49f603384ef286a49f436786c1287b50ec05e816ca8774a6415f82bd02f249e293ed435087a13bc2cc864b07a615541c9927d287305b4063826ea86f1324204543589de03c4a1a86cf0d820b0c15f8197065205b47a8826ea86b03c48ac843d0b32192c1e9880b00220e5c277816d018e09bc98885cf065219c4160542b82f250aaa19c86d04e221a2a18c5250a5e17ca8c5c51f231548c64df9231139150be25884b3095e29c2a16c97104f625e246bc99513f209d44e148d591ae09c446a542b82f60842a14c5550715493e2aa924e8ee7134c3b98154a12b1b9c1469094a84f056406e4e718856265a72cce711cb2076c0f98d649cb335640f38e589ce339c46c581d91d111a7602180470d3950962b18584a83350644bc52c1874e14a422a4fd59faa092c122803f258111de23b9062a84713bc0b7540f938a09c44d7540d89624afa137d40f04dd499609b8ac59e42499419a426f938250341378ac4a843178421c92ca951b0d3c546541f92e625e413a896ea83b0bfc8b8541b9df6447aa0cc97104e225ca546c34d151909be1378992a2af12c425784ad17d93a860a7801f0926037273ec4d306a2455a6e9cdd31d4235bc73e804f03be4142a0bc30705fe2642a07d40f134a09ec4c6541586720cf44dc541384e226e2a08cfdf04292cee5ec8b3b223e2f22231c4cf08c54936009924ca81f09c413a898aa81b09bc4d5425586b604d412a540ba3de1c1a117c13301d608bc9d1540986b6481212acef70f461ea40a9825505a5501e3f38a249e4f3c9c37c514b8aa6452c2f54f318a963cc221ac3d9086a10228a9c14922a5501618681b90eb6407aa01c55b0cf950062ab81a6a7ff163c36d52d1831a4b4207bc36b026e1b9c79080f68cb7196c25453fd85320cd29fdc5e527f319d438142d585120d5c16a41078aa619f2074c10701d14fde0ed8d84a7570d849d547bf85121efa154c33705514fd60228242a7e70cdc19c8b28a7cf0a4c9f353f1822a4762832c17320ca06c29f7c33d0df14fb607382a8908f15e442353eb887a121a9f4c0e7229d2f061ab835f17811bee1a186faa7cf0c347f65397a72e48929f2c0a1029d4a861b081b906be13647f692a105d94f8e3378704a7c30c3417653df831e084a9eec2430b4e4f6e2ab85ea8f7f0d043df93a28e3b13a429986a10c2e1c729ecc65f08a20a629ebc2f926c14e1e1af9386a7ab0a541764ef583720d8477a481b8922206a9e9c1b906c23cb29bbc35326ed4f461df8078a79f114c33053cd8d6a4f328b4c28922d11eb636d87ad0db94f363608660a69f4d3c108516985f2)) (q (ReplayFast.packedGroup 6 0x1bac3748327065a05e433f856b05960bb45b185330a6a155c2ad8d0d1a22194c8328d0f0f1e1fb6127842518ad1e3e65a82cb0ad601840e981b10f1e1fb4346846128ca3c3a832c2510b4a41925b1ccb505960cc4193857504ca343c1288b6328cb0f0c67f4f89996a331c3758331094a1ba4199849d064e125c19681790aba0eec42385331a260bb42ba82cb04ca343c1288b62879300ec37584a50dd20ccc24e849702f221242ae88470a6615842ba83c9104e162c7c486351a323ce467948498dd60cc419386e7109232ac660856720ce3d9466586210c6a15d430f8f4f1985212637586e902f2212429985610aea51947c48cdca8cb14ec2c351939a32419c66d48498aae156c8308567196e32ec3188848a0c3209c8308d1a8793333c8c985370b1618d466483c91985518e29d853919bd01ee02f820300f5517e104807e9f77015c0f0824f1f7536de11b8db689ff13fc2375459885e16e46595455a8aa28ec2e18a1ca8ab16f42dd8a1ea89715b42bb8214a86b159c2c3463d8ada18f42d05431936e267c13d8a029f77159c7dd541d9f3e3e749b053af81ca4ebc98d540b8bf63e4a88dc4c322354f3e072930b279b3cec41d53bd81fe3e8417d934c831315240c450e7856a439a9d4cd8f02523862974d2e903c6075c6ae539f87b6103a410c02310414e5635986bb0d723a8a994c0531043077c03947ff87e200bc41087fe870b165c1c286b30d72363c35986b90d7616549948ea2a5474a8c88a4499893214329baca11085628721c2c59500fd06260c48384a69310c45045329824e39a47264acd8b7a2b3298cc0ff06ae1dca98ac72d24414c1e262814ea48b0ca4922501ba616406c0aa52ff85124ef2971c4d1067a0d4c27a87f70ff2200c4288efb0e9a445437b83730cfe198c17b86d8a5bb19dc38452878e3e502a003c369000d4a162408166a22f1f9c3349116a4cf0d74a215261895a12c4589523186164b8a90fc30f250d3d361b38f4ca10b078484251d5806247528b1c34122c5478605f9374852f0a5c9e742298c2a08a28b2c4cb243d21062c78840996712c4659512f80d644ba885d27925320b025b0c35916c139c619d8e70a2130d34a0e50c58a9a4b720abc34f02ad42b6268910909e5429e23982ac96db0d4c1a7834d16d93f560bd90ac9f5f35dc1d58d8a9d7f0d1c37b4e89a522447a742c33d250939c698f81449ba73cac88f4b3b86a2481252ac76b23e60244123832922011a761a88fae8c7f447c4d54607a46225ca301c49d094a109a156c06b074d07262be8532817b02f484e414b83e6076474240bd829602f46e98b3b09de1b3c31d943d265242fc0cc92292612121a0a5c0bd1ba618ec59d86cf0d821ad485f8197033250f41cc814b24520ab49e780f5003e3f4404d8246829750f485f82bf0332518a05ecdd30c7a072405e860f0c0e2cec8ee910b1cfe13bc34e872b0c7650f430184eb02721c9420f93290db242fc33f8e69033242843498847064212ac15f814b14aa268a0e4c4ef1676374c31d863f039202f46e9860f0c0e0c3c88586b706161b0c2778b3b0d3a1cac31d943d0c7a17dc392925522ae493c914829126124f3c99f90a1069635944d18e711f251a7631f863d07a60e6431d943d265218fc0e4869d10163f5412291df2189374e59d8dd30d821b3c9a484eb017a13bc74490a70bb63afa853c0bd09d62cec6e98e890d821b3c85f819909de4d2475fd261090d3a2636086cf26921b2c21e8397084e192c2e7849f05224f326e9c0bd1676429c8b292d328c213ac8f091dd22aa512c75f8645287a493c930822d0c423a246e95261a6120e7c917524f8cf2493a744d1dd28c239fc74494689d7f4b4c27591550c96518473f8e711d7e0904a2c51e18c8e16342c986b30d7e1904213943d093e49b491751658d862cec05e90a709d645548b2864523c2495634e838ca3c302f459d92d3214e51848b28645287a10a4366830b061e1b0c39291e126120e7c917924f8332157a917c533044a4c1a8f0c4f71aca1fdc42889a309a25194a2f8990a2cb1b341878b3b25a613bc05e90a709d64554213864b092a5184a14945902de0acc98c50a789d6455421e83970b32109c1e9849f07be192c85385db249e202c1c99261008e4782853c5db0d861adc93685cf02fa4c52744c28d06c64ea497f4d659d12362c0f08d649f9b147c1d34b3b89d602f42778b3b0c8a18ec213915507be0f847e6872b0d9e1b042f994310aae0b0ca3390a102de01ac93c4fcd89de02f459d8fcd0c7613ac322842707be455432094550e5617cc33c85570db2519c73490a09f9b18ec2758645084e0f841ef91550c820e5c1cc90a71f9a0f4c360872b0be650c42ab82c324f205ba7e6c5550be61bf47e650a78c7613ac322842707be4554320872b0d9e17cc2aa83d29f9b50d44058011008e495433d4ebf9d7e3aec7538dbd1baa360c74183af21812ceea11916528aa166c10d8191245e086405e84ef24ce1b0459d8487261241147e6863f273d3f3632587f10c0e180c7e64b3ba4ce1b0435a916528aa166c917821928561cac21e84830c961fc459d83d9076e50da59dc6070bee02f43929157073248a4853926d01fa112c9ca8bdb09e61fdc3fc87e11df6119459d5395a40613447cf8353221344243fb5267a8aa45942cd821b2856) (ReplayFast.packedGroup 6 0x14d40ca81930cca208c317858510263d042e28cc1024e3202411ccd9190e00a41f480511ed11f5e317858510263d042e28c6902463202332c1d31fc619946638cc1199a31943178f848ccb18cc33287d71032209c9dd466588660fa40948c688b8b00a484c450f804a05e428785198aba0722287c50f05d20dfc01281fd03a614642ab81950326332466d8d1b20c2204c7a08033024e31c47f18c888a3300940bc81c98dd61ba40e4450f804a080437586e902f234342be851885d30dfc01281fd04021bac37481790ac23e24174850f0a323432287c025040207f41bf85611f1205e417486eb0dd2159428785198aae14ca287ccc9047e049c680847519110ba6319850f198233642b28ce1024e320423e82e88a1f143c01483e923090dfe01281fd040206b40e986eb094a1ba424b8179184a30542be8f890a66306429a85570ab6063c0c98375184e30ac318858b102620447a0882f104630845b18c290832306c204909907d200141bf85190b8a159461786b51859146637285190cca19ac1828bcc8ccb19a42db8b228b8b207433285c496c7309461386311832129424b86e50bee158c2d28b631836192c20483e9173e2fdc334837e96c7106c3008c04904312c497145878dd61b949b685eb04820f8c601802f20b111d623a82e88af700a48c042e98dd21b9c2bd82e90d5100960d681d328d23b6c0128c130b0e32b4404c3af19621b2465d86bd197a483c40988191e821d4c014803318c6011415980f901a231ec3c8c05100e5161e0d68025182651a476d81d3066215742c38caf193a43ec123830f1ead161e7c48575197218ac24e81790aba125c37584a50666211c65e83b119621b241db8cbb1ed6483c1f183c7a1da2052012c025035a51a461086cf185d009601287bb10221e443a98edb0ace51a40e986e90dca0f1c2c388090aba0ac47c48eef1a3e0ec482b48098b0e1d7ca3188088b0f161c3af94630ace50d42c183af0c562d8a2c3c3b507f90f1e01287bb10221e443a98edb0ace51a40e986c90b0e3e244108eef061e0f1a410c0530a6e14e468f8d1b076220841db902b18893bbe7b983b11ddd3dce2ba907d19e5161ea3486c9004a1eec40887910ea63b6c0e994630b0e202640483b1075e334a404c5670b0a202431a8cd29013014c01480728b0f51a436480250f76204476d856728c6074c40483af0b0d2026a3181d3083241f466e402580a63b6ca3481d3004a0ec41d78809061e500a6abcf791aae3dcaa01cf791aae3dcc1e3841919b90f1e1e38f569ee733cc2128c52878f012419883c69a3f14dc29c8d1b193a33d2404cd5716c50096a34875f1012014c0e98edb004a355c7bc8cdd084a3142404cedb004a202440c875300524ca2404d46303a650d23afc6e90dca0ad4a0142b1856a19f2012c0531db6159ca3481d31aae1d7c4048cf30c6a0ac415a82b31a4631cc29c80250eab16143aa93288563014c6ab855d0dd61294199849d092e05e415888471a490ac60298d571ef2316c8038c8b00ce0ac46218d1f10410ac602982b1011234647ba91bb01a220646398753004a01ca3afcf8900923dca001c0530832106c6878c570ad2355c3c8875f0ea6000a76dd469041651b21e3cedb078e091aa36cd1728d71b3c67f5469835a46b410c5467875239a29ddc12918dd46b60bc855123471bac37493baa30704a46365065a00a4082776c0230a6e460a667c3f10701323e0938c889893014c40641af8aea3e240d74b6399ae340c404c5751f111fb620c8c28836b014c37586e90dce05e47c485330a6a1fb440081b50d5211c440441b5836a323a404c053036a3212400c127190d1fb637486e70fda344c354847119fd1fb637486e7075e338466b878f88e21aa21e4c3fd18310a1629b86230b05082666b83ab19d906ce04191a2835f106466941ad80c206b41d490d6835b08240ff820d03a60c9c196878f0f7606b46638cb5035e321c0d990750786344c1768b63214d06ce10681ad19fd06be02c82c91aae06bc3f68d0e835b1e3c3dd820903a606b40d985671ef20a1464280591dda355c627842519950a167bc8567050a31f46249075191e0b2c0d88251084a322a142c5671dda401c83a8cce836707fc01d8cb100c220020d6c1d303fe08241e488131e8206b42b08567050906b60e9878f0f761ba437381ad20ca3de40d98fb7049a0b14404857908fa1aa2404c2c5041246b44048c4ea35b074c3c787bb1f9e202462e506583fe00ec02e8cb110030f0c03c428583fe00ec37586e902f23e242998cad0ab6064c65d80331fc6318a0d6c1d303fe1e3c3dd86e90dce06b42bc907508fa1aa41628cb11ef206c4126880118a906b6196832703fe0824176833120ca46b40e981ff04121e3c1e488150f361eec01d81ad050a3de462e82cb189d0a166558285195e0efc7d4428583a618d417f8284835b06b4a3351ad865a0c9c0ff820905da074c3c787bb0dd60cc43748179235a098c4df94671ef2094462d85751f1214cc62885570832000462c83e918a5519e37586e902f231341298cb90aea3e242998cad0aae10640008cb707d232ba8d6c32d064e07fc10482ed066241968d688088f1f204410481ff03a60f243c74f898dd61ba40bc855d0a651e3e106878f1a2641d467f478f841a07fc1048f8919b20dd465a8cc703a6)))) (q (q (q (ReplayFast.packedGroup 6 0x20441cd87bb15b21a240d84001834208b466991ad19de14ec1ba80cb004a1bac2528333093a125c0bc85b3056233d40028cc3000233cc2d286230ac61e4c4098811103a171c32581f711be1cdc329866719ee2bbc0cc8846800346b46778631034205e437486eb0aea14cc0cd8199235a33bc0028cc303ee0ac467a8cd3019600942c5881310223d040198c6b0002159c2b28caf19ee01b47368c83024e40dc60d400199ea334c7a0803318d600044138cec8003330c6778cf519a614ec1ba86e519ee194c1d49041195e05cc40682cb0e6e00042da8af887530c9c1968fe305dd00168d68cef056233d40d0822d19a614ec5ff80cb004a1b7c1d48caf208201b428882c505c2320c67b86530aca0014679883f18a618c402a85811022206441b87530d1a11847878ced0786306c01481f900e500162b286530a760dd42d286230f2617d440988110e1e1c3440e8f410f8a20dc1e485c702ea00140bb868d07ca0fbc378876307050ea61588cf50342334c0708457033616dc8d68cef0a76032c012871710263d041d48c390c623eec8048c528e2f50d40f3909b183516de8d68cef0ace14ec0658c6b104600ca22bd1ad19de159c0b9853b06ea032c01286eb094a1ba4199849d092e05e442381e30a6633dc63585750ca600cc38b8cf2856346b46778cd30196009437584a50dd20ccc24e84970dca05e42ad81c9108e14cc2b0857519e6188c1588cf7195e14ec193832d19860bb40f282cb20ca2bdc60d83c319d9068666991ad19de14ec07080cb004a1b94196817908ae30e42e68cf107e20ea47a088130b6e33d42ad874f0f1e068485b81c916222b249c48caf0b7646ec60d45b799a614ec1f883750e7e330c3f281f70b6e33b23f2c6e516222f8c67681fb0786306a2e6c6eb0dca173239fccfb09071b3c676445799a6032c01280410be2068c14d855b19ea115c1598c6b0e7e194c67b86b719f5115e8d68cef004a01040d1855b19ea30446788cd30a760dd45ff80e101961b7c37286e71986205c67685b716122c6458883c3090a0f941f7848318362c5c5898b1509a2049c22b87e508c916de67d85b70d6a33da2dbd20f0ca6159440885b71592234c2da87368b6f16dc2e188dd0e6d209e35a8cfa90473d0440986310b01205e0fb8cc280ef017c03b478f8ab600940d181a10076330c0fd8c1a8e7b1bac37293da8ccb4024628457b8d6a194228ccd01182230ea1d4c02f199d0ba65848b030cd22b9a12bc6e50dce142c39941e3808a43d20d6c1e32041038601284a5092e102c608840881970ea406580e10359032e06591ad0752095c1fe8cd884af032c1d483b105d207e41fe82568793169431185c884af00946698cd704ae337c1e48cad208220f4162841908c211c466e8ce10ac641f432988168793159c20c8cdd20fa20443dd90ff0a310ba606583a907fa335ca3182578d8233a20d6c0cb07520f22065c1790dd21bac06585330aea15840e482e907560ebc29d83a901c2306c6098c290836301431581e1200a3de20cecc2918260cc4193826503c21e3a070c0251ff9032e17483ab075e0ea4012804d1ffa306a026c55b0aae14ec1ba8327065a106c065804d00d601b40308c0b182630846138c2b180a159c20c8c290b4a095c0708c2d0d7a0bac0d640e182e6194c168851d20e206da065c51f0836156c2ab853b06ea0dec2528497074e1064065803b008a01040ce8c21184e30ac6028c29180e053c6018411214e11c42b185a508b20fc40418c0b185a29ac5cd892700aa194c070851c8197147c1d384190836156c2ab853b06f6009419884a5093a0c9c24b817900fa30846138c2b180a30a485384710c46158c2d28c0b02c230b402a86530af6023c20880cb087e059c7508247033d15ee28f841b074e429c193849d02c205e42bd843f02d915ee2838449250a0cb42508149013a4292065cc0506ea0cc42528c03011e00bc1f88083003e24b4065873c80fb009403e42e9804a46b41748c2507523ff2174c3ad075200946778cff05d20dfc2bd86648f1f09445684665990e1af46899041196a0b4419883270832106c687826d18ae095c0388ad08af71af40128331064e0cb417a850f9e9e43821bfc47321ed0ba61d4802506620c9c1968cc7105e519c0358f0108e6344c787857d225e106c6878cb504da315c0f182cb04ae2b420d6c6e90dce15e43c74195a08245ec41e402586620c9c19681ad004a08040fe8195075215f441e8f8906fe143c61283ad19de0ba467f450f875220f42be8331064e0cb41d783ab18420ba460d437f875220f42be8331064e0cb460c8cd90762334c66b82e99e9e429c23891d0832b05e401281c9032606542ad85570afa143c174837f03fa08040e98665104e2d8c411857a96c7074c012820103fa0dfc17481790392155c2ad850f0afa06540c98665105f2004663457b8af620bc647457b98fa01442bd90670832332a417c82f024e3232417c58b10263d040198eed024e31848418c30904f330c0938c828ccb19946778cf519e23f8c3188c6b0b163cd401946659e021992411c6310c56106468c4665998a3f8c8c1450f8a1e0ba41bf802503fa334c660857d024e32047808cd68a33106c628450f804a05e428c42e9804a05e4174855b03910ba61bf802503fa08040e9817905d2143c2be81c91f12) (ReplayFast.packedGroup 6 0x11721dec35306e50ea679591b88737198c06f927e85bb0b7483643838b4e16ac13443818a3e149c2f742c58c660ace81485150b910ac6999902484af039c0718a4e847f2bac0728a44809f013c1d8807283f714f42c241b5a856236a0d7cd8b03da35620d0c3470b7612c437c419f87d61e120cec3ff0aa60e2a065cf43229a130c0b440b1806a0e0a03ec23703d23eaa019c049000246fc6ec402f86923c648dc402583c207dc6554003985a0b2c0ce400180023e241cb83fd000305e401781c90a6a00cc8d680030002032c0128cd900520fa41c086331f79009601980030002032c01285c51e82204c317919a804b0004019862f005e0094870824d0006032c19681f900fa33047e0822d047230dc09380410be23a940a480b1190101f6000800303f200cc3178179005e072429a802521c2093482080cb0a220b8467085651f821f5c11682b2805f00cc8d680030002032c017862f0a6e01f46568fbb00a63144415842519b901f600080330196000c8d6802f0c5e17147a08813237607e44048848805f336465a80290a820fa40178380806746b40018001019601f466d8d0d005214ec0198cb701c3079c2b386350ea900ce03e81790dd21bac0708d190aea14cc2ad8d1b0006336c01491ad1a1a032c012883f0066316402780730ea6206490781a11a01038603e91ad1a1a000421480250bee18a4019864b133d01f603e91ad0006000421480e10196009437481791822155c39e85cd0b9e07242ba819f07d630fc6218c350a7647120cfc1790aae07248d68003019633640cf8cad00a6203a03ec001085203840128331064e05e403e8cdb033e155c2fb81c900660994656825115ad01f68d68003000210a407080cb0dd205e4014807d1a1a155c39e85cd0b9e07242b08575196a343c12881b080fb000c014806f235a0004214807d07a60384065853b1f4e3d044098033036a1cf40d78621284906d629d8033019606d4a1a8cb6836b00cc00180cb02f207242ad8d1b241e068611f86bd08ea323c664407d800210a407080cb004a2c04019d1ad0006000421480e10dd205e40fc81df1a1a32d439e85cd0afa173a002c6252059000e8d68001085203840128179000600140198c27183230442ab873d035e300c0e486210ac60684609403380fa067c0198d01035f000421480e1004a1bac37481791822155c39e81c90a6618842b08575188632e40d0c1e11f0d067e37586e902f2336c66e855702e715d4299407d800210a407080cb02f218a403e8cdb0aae17340e4822d195a07841288fc080fb158c0008629019614ec019858110263d047818025094a127424b84a10a3100ce030803b004a40c2002c003000210a407080cb004a1bac19886e9064e05e46868cd9184a30442ab8c3f039214cc1f58cb50aea343c132825128ca2dea001c025000616cc000842901c2032c0128c25183218bc1f48005078e4222002cc250ace15946098c2d00da3f942108b01161e15ec1e940038076426a000c001000a000c8d6807d1849000e8d680050002032c0128331064e00cc2878003196900ce8d681df034232d2002c033000a06bc66e400580660004002807d0fd900160198001000a032c012819f0ebe106469181730c42095c693417380520dd429b86e50dce06d465c81730ace079c02991bb102620446818f410f760ef435e90591f6e2c245858d250b6a3e8a0dad041058a0b8469285650ca616044088d03106e0ef434684611079067e0198001000a14dc1588419077a15fc0658025064e0cb466581fb033e3c040ca82eb191632e457b82cd03690ac601980010832340a0cfc57d0af232e46248d2480670004019807d807601841df807c806700042b180050c4614dc065802506620c9c0198c1903f2161440887bb009a143c656404d84a2104a019c0010ac600143118537019600943ff82b1033e300c8738c2b213e032c0128033180e078c61083bd0099067e0658623004a07e40cf42b38566414a158c57f084200940658001000a188c0cfc99f087a2652017c7512651001606580250dd61ba40bc91ad000a33646868c110aae30fc0e48533005e32d42b085751a1e09440d8819f184906c60ef80531f85001620c802506620c9c002850f004a07840fc8c13033f0efc7fe40058362001406580250dd61b940cf8d1926da17342218994833f032c012906710263d04158819f005200bc613916f1881067e158853b019600941c1839b0346067c28f855b1a3600cc6388d0105660ef47808cc9191e01321cdc0cb004a125c02280411a0231c40a783bd01ca292a158c0cb004a44942e68021232906c6065802506620c9c0bc8cdb19ba155c0e48cad04ca09444078ad500a60efc60c400581961bac2528333093a125c0bc80052326419c2ab81c9108e2124692875f241e348a002c8110f7605e40028d190aae072465c8f790836316a002c8131e8214ec06580250c56001458383bd077e34042ab873d0b0e0f8c0148380800b20443dd8005034300940cdc331064e143a002c02506620c9c13280050c8a091c65b916f04a2104c61340058196009465f825108262b541df8c2e8003032c01286eb066212943748333093a0c9c24b86e50dce05e40708cd3235a33bc0d0800119e2155c2f585cf0392211c2b08575195e099467b8cf303c209448338ae115aa)) (q (ReplayFast.packedGroup 6 0x32640f68cdb046e150c6698635092e12942048331048a1bac3748b43168a239456383ed0c9614cca258c371f8a3f7c6568fbb18a10a1624b84a5081208fc0c28001050a15041e4855f06fe0fd431882cd0212208c01a81ed23661fd2166c3f500020eac16686cf19350fd60008331048a1bac3748c9f19de08dc1f486331696239c0b9864a86ff125c252840900020cc412286eb0dd21584299837f193e33bc11b83e911cd0dfe0bd85650ace0dfc65783e912490f26361818486ff0eac10486bd19ed0b363188541006a08dc86d42858d9e340211fc6cd030907be11c8c32835b00d47a08f63016219a40c34185800232a40c282cd03da345a0c2c1ad1a1606143688d16830b342c0f78d2f035a0004654853d0aca061463b83f51ec6204c11f8cfb0c6a160a11fc1ad1a1608fc0c28c7707ea3d8c4098781103e07bc69784191a4e0a14200837f188d0a162b28001195214f437586e50b060a14310908d1a410dfe0008ca90a7a0f8c1ff8d2104760f220c2c001195214f411f8d0b094a125c72985550e7634841f1837f188e103c11d81850f02207c1e484191a4d0dfe11f873b06fe100467d83b1185e0f2e030903286ff0004654853d047e342c0f78d2f035a129424b837f079632443c583f518ee394c2aa873b081e403c8198149185e02040138ece8f171df47b187bb1026401c9078cbf1a5616260bd855903910fd60008ca923aa1b2469543cb9a1608fc0f78d2f035a000465490a70a3e1b247298d2b18ee483c7b691d486ff1624617837f19224bf411f81ef1a5e3bfc695873b241e106c200881918be0fd4623437f847e342c8538d1d0832147c65f841b1a4e388c62f90c1188d08fe68581ef1a5e06b467483cb047e30bc3c586d11a2e1e441bf8c908f2321040008ca9006a1e42420c565000232a42a48eb68f171e2c1668d168f1708fc6178cfb079600046548ce90a9200d468581ef1a5e159407086351eca32fc40c883d0ea611cc0398051192108fe1e58ce900c208fc68b858919f60004654819f2066311a2c4c061000232a420c90331a4e162462343cb99d2000465482cd1a2e0ebc1d58c2f19f6018420c8d272066311c1e5857d197e18ac39cc25104ad0f2e0308d0b035a40cc62381ef1a5e0004654803506ea05c4853841b1922317c02a903f18ee033404187390f16401c83b8cbe859b342c36881ac847f33a468581ad000232a41968061041e413c3628c770582474c69541ef835a1af468541ad99a208fc61781ad1cd20b320d6c841079634bc36a8d1719a20004654823f185e07bc65f8217035a2c543c583af1ec633a478d8eff18ed21061e586db162e15f441e8e5f214e12048ec816c8797342c1e586b91a5d0f2e58b83cb19a20004654823f185e07bc01386eb065a12843628d2b21e61df43dd81ad197e05ec2b88841039d2c5e58b857d047e30bc66881271922429c6854b17864e0cb41768e6905d50f2e0358cd1047e30bc166c127192108fe0308001195233440f48327092e0cb468582cd162e0f2c35c86c505da0bbc15e82072002413c01b8c77029e08fa58bc00119520a7c3628d2a87970b346858001195233440f4832d0d8a34ac15e8b17209e0f2c63b904319d12c5e35c8d2f0dd60cb425082071082463465f42cd9a1641d468b8d0b19a20c9c1968d2f0daa2c5c16682ef0afa429a166d00b19d215940008ca903d20cc437486e516c631dc01c8b19053619f407c855301a234841228c91046e0b341828b309633000465480350a7a0cc41938b19030d2d8e0008ca90a7a07a419883271e362c667b188131cbe160c7a7863519f52c5e6978001195233440f48327065a32fc10982ed0596413c63b82bb053a2b8a58ac327065a19fc1768fac96270c143c9414181ca0502587c247048a02247ac4af9a2fe3c323c6c3290575095e0f682350f1908fe12b823e95d7003c7fa4ad995b22bac6de83e91b752bae1f683f11d4d2b6675e8dc307d63aba221c443090d2b5e2598f9f1f3a2372527d08b0ff1199e19b8666948b0dcc25791fe925b1a7c3c749279cfa094c85648df89be1c5246ec33b0779236e268911291a70d74a054849868a4c6a41bc35f240920be2cc864e9057000464d48278e8a1be2411c001046e042240bc4b7089a039c88b481183d607540f68d66901f39540ef8d54901b39e40f08e5c90130d647c948058a7600d40f690e88fff3c9c8954145868a08e40a247ed80020cc412247e58252377a3ebc33d0cb91e4e59d8ef922ed1e3e186913c8f0b0cec9d74765a6ea10bc9a447638d961ae4900475fa63603943b2475d82021dca3aacf9d06e509ae1b5826a8ea3167403c474f81ce4ef239fc103275d1cf62ef8ee48e6f17747724717a7461f7c22f470f80e204c2386c1310ece1edc1b9466b967604049a64667860a0dca317c67f21dd18962ef92148beb19dc15f45f1851a0d9499745cd9e2e050a2e3c33d258d17162cc865085870c3c0c582c28b6f3cec27b458786ba42b22c2c353288516063fc8efb0fcd15ee1b292308ab719f436e451985124e8205bd055016d02e63ae80b88a2b08d46e1450fa026117227dc8330cd5062601a818888af13ec2544421900a43ca1d4d2eb23710c7e1d4930a82ef374c8ba417582ea05dc18f44138ff21dac90943ef897e1ec48dc43e58a123aaa1e3c76d0fba) (ReplayFast.packedGroup 6 0x198c35582ed15ee06b43988b0515f612c419e81b1257d06b6026857f0046000405882170dce00941968327030a1aac1768af70cc61b94583873315f606b4039827f158d06b63728b09067a0614252850b035a06c6427874d258d06b6737933b0dea292c58085b3286d02c60118001009a15fc80a407b83623312029c32d064e0bb46628cb100a6341a02dcc2d0002303c60a8327065a304c176805383ae4622026c04d030a02c436586e9030a008c02986bf00021bac198805b00f6152c1228001035a331464d81b503cf08dc68041b5958606c614f8d04835b00040d68c1503d2303a03dc6e90dd6016c0008331064e18f48d1817b0a564dcc2d08641048a06c403d81ad181d06c646a81b4835b00040f581f5192d016ea15805a83370bfc9c340b1809a02c47d480112346165c03f40b1830a1b2c0c286b30161060e2b8820725b102c6250849d08fe3e3a03dc1e903aa32aa02dc58f1f65014e000832d0d7e0af2026c023030a00041968cc7009a014c109805f00b601ec15d903318de000464f81e90662125c37286e7187e090c0a7823503062cb45978a510f06049407284bf106633fc643850908ea2ca468984d109e61fe477d8e6f0a8e399203dc04d0002014c871821280b7013400080530426017c64f8cc7053a40fc637405380fe01360008c9f198e07a41968c250436009c03d82bd1a220a7c8798ae70efa1eec029804d19b20eb40cd8cee809b000464f8073158608dc11a804c80a730940008c9f198e07a465a80531f9e016c689407b8d8233fa02dccc71cd22002011c023047e016a026cc3f20563432011c1ad00f606c401181850d861adc36780b11a0e32c420c85651a0618ac802804c80f706b4011823f030a125c20c807b00c20f2c285816f00f200e40a7407b86620c9c13281b10002304c10a8c290c56094456e8645048a01ec56041e18c56340a0d8c00103da078464a41ad804606b419883271e9e0c3472f41ad8336008a0cfc00103da07e460740e18002079c0f98c948163000429e85391949014661083b119d9013ea0d87b4805312fc73840238052008c8248061004700a411f81850002008c027807b00a2327c11b8d0c80f700046078237184d01460c2823f0052008c02780510c6a00041d8807b194214f401380e1196e28442be883d00da127425080b10c9501ee02883b103f218d40008537046e01ec10a8c95160e3eec3258425189501ee02886e500da15f42c588150faa10cc2e18be716121fc41e44051904633c2027c023000201ec028810919e2306c0f6853d004e18c43fa8f631026160c2b2804e80a301ec039802300a218d4000849d09420ec40fc8ac7168a0854325806d107a15f4058c60f1eaa1b3c17082df08fd01ee03d80230002327c6778d0d184a18cc2a181eb004e3eac3be87810f76207c3cd8283049a3a3c1f1902d1a1e10942ba8c57058a32d403680b080f7008c03984a5092e103c0cf807b19de34348be8c3e80f7008c039807b033e26b41d88050833f00040cf81ef1941067e11b8235188101ee000810919e2306c61c81ed0c62371c12b877d049a1eec03d8caf00da15f4058c3c921c101ee0298d56804701cc00086eb0dd21b942aa902b0bda17cc310863b1faa085403d8023021230e46798739195d008e198832704ca02c40f08022816300046098c95197248cc61a40238002159c058819f181e328c61983b104a2008c0d8419f8a7a08d41668c0281632b1c56083b104a230a203dc001193e309461f8d0f196a204411a878880e70004198824320561fb2014c23f0052016ea358184805306140148482809f1adc67b4029850a06140008331094a125c372804f0052016c31d83cb081646a202dc3ab000202c465181ed00e600dc03d80791972016c8428c5a816302c4367882a8163158c1d5863503da067c05890c30c0502c6252849d092e12843678c3a80530614142804f075614ec31a80010dd60cc425284970dca00a420582430be614842a9863b00a207e4039856320ce3e1c4098c33035a3112039c0011946067c6214029830a00a4028c6cf184100a60c2823f050a013c0fd83ab0c6a000401481f901620dfc31d8ca320ce20643a9857d00e620ac02890a718f10dfe1d58a108163061411f81fb075618d4508863503f200a41d5853b0dd61b9431d837f0ac6419c402881310320f8c7a08f630ea602c48e7818700e608b407380510be6154c0bd84a5093a109c04481ad18ea323401f8efc835b1b940d68a1287930c347aa437f82f61294374849d03923f5421385531a461f1c8048c7283f70eac000821503f632540f6899483f70eac29d863500020cc419381e1160e18ec1328ad504a2328c614803501c1013e0008c990a7a07ec11a8c37009e32b41e58c19059b0ec401380e0809f000464c81fb046a30dc02782cd1831013e0bd8001193207b431a81c90aa6337c0008c99004e0ec42c58813102a20647b187d50ea64754219804f18d20f8c33241fb800232640f6863503f630641d880270fea3d8c8e141fb866200040fd83cb04850b3601b807a83f7000464c81ed0c6a07ec60c837f06620c9c5a28ac70c76080c66e8cad04ca094458d41fb800232641d88027168a1fd431d8f6319ba204c2b181fa850b08fc0c28001050a0b34361855e859b3364166837f8d9e0822166ccd90002))) (q (q (ReplayFast.packedGroup 6 0x1dac77d8194888f05ec008801702f24d3c9e14403888e20ba168c72704d5016602c8888850b13748f541f18e6247aa02cc0590a4a05ec008801d0a6205fc33e80f908060b440b2863d0aca0d8c0f886bd113212dc14288a511ee240c98e84d50ed20b3442882f722724452142c669050a21722b2c05908060b440b2863d0aca1b7c19e8669114a23b498e85ed27391b7e02c88988acb1b7c47f88b50aca244236fc6df24fe229236fc6df24fe22a236fc3050d830a24797463d91de22b448f863d097219a43b687dd229e246c35e89070bda146235ec17b02fe0d8c08a869f05e90b462018011003a03e4292853100b219f40b1887305a221ea351c59f0db10b4644c86690d460b4446786b586a61992168c17b1bea005c00e872703c2046445f8de102060b4446486971c411a8e1a886658c061f9a201c0e710e50d0645780e311e90a160bd8df502f237b41828dff061a075447082c711c503ce07280e71149016602c8485002e14ac24083a680b30164396914d10e6130c008801d01f2053c85788890e5a130c8238403053e039c4428285110102a60a8816480b3007400880f310e61cb402c88af01ce386202cc01d002203cc439872d0a4a0d0433280a901c622248fa8885072605ec0bc8de91be64ebc3af8dab1c0a01640ec809506fa1dfa332c30510f502a6008801b0152479c9cc463d915a4e8c48b461986824f12301c84f0c031d3433345ed85f60bfc47745cd802200740bf817925e9162e09b86e51e4116263538e6a8923172c2c4871b09223d0a2c4c3231e8612542d842c98d460b222b2c2f90f7d15860dc8f7c8a8351544d789b70b7226e229dc53b1a9638bc0948ddc8a7714ec69f81271bf114ee09281231ad914e6134919704c514de29b853903ee07d46ad45398a6e39840fc8d548a6f07a430c449d84d24dcc93740138026002c0554497a36e0552241c28d0fd511d637084b70e6911c63b5931c88bf1ecc33344338b1e085a204c67f1f2d100626781b487ff1144086847e87eb006400a943a8793137423f8419092614321bfc3d9099617a472b80a72472456c79b436f8bd248d2176c4d1095a1d143f342eb8d2e19bc0fd82c885d3404c22f42e186a6199a05fc221013602fc89342cd8676173446e42c989ca1c52163c353058b0cdc25f93c4853f10ec823429da69a0552142c37d1c09079e26f84c30e32079c38d423fa63e4c6a119c4b901d61c5a104c101260907ee30b91e483e7149c185828d0a52147c91641f18e4e4b5a0f7d3e327f63d0c2e9853283cf15cc7cd8f4283c31a6490841738b4e05ca0ebc4850b321b4a0dac4ad09e506c6398859b0c9d02c626c80b0835b1da44228194830b12fc7388185005d06761c480a3081506568f991b9030b02442d991c081630d7c77b8851237a1c4c05985f72411016e78285c680a73a8c77082cb1d15013622684cf08c9009e19686e500020aec33e4025808642bc1c985590e11008e1858f7c8007009c00186b50309000e058805b00460134029857f0002084c0ca819d00fe159c0128001084a000c1d88cc3021233cc67b853d0c564192001c0010afe084c196832705da000c60a419d995e0ec403f8c12832b106c058c023009a014c01280270afe06140008331064e1b94373832d0d6a1b0417682bd0426098c0ca80b1189e14241278ae115be2b6c5678ad115a612c41a1941c8163000419682bd01622b8c1828af4832b0cc4193826300020cb415e86e50dce32ac64a8cbb189a0a7c2848ae515e22bcc5678aed06a6094c25890ac816300041658ca71a52317414f824f159d016e029804d0afe008c0008213004601340298025004e061405886e700460134029802516161b945848027030a000419684b109a213cc3fc8efb0d820af402d40b18a122c1203ec4b109a2209a03dc4b7222d014e013802300a60132039c03d0719014e2be883d00da0cb419390a7032a11c41778e5f214e47642bf8001092e120410d903f00f200dc0a78166804f01340008c9b00463314600807300a6009c0bd857f0dbe1b94373832d039220f42aa85591a020af4682807b17322e5c37886d90d3e19fc7348e5f171232148ec921506b20b1c54b8b210466482a039c053004e05ec02680230002326c6628cd703e20724039881320ce340c20c905719d901ce0008c9b006a33140f8853d1ec6473c0c3807b0aa6079a02dcae70fce2c0a029c027009a008c02d82090832331402985390002326c66b8d0303e200d42b190f31ec6204c0f0858280b70614011804d004e3314029866300020cb415e817b0afe1b943738c9b00f607242aa8d0100e608dc3188b2d165e2cac36c86ef0e6219fc58f8b2906de510a029ccc502f6000464d8d050a7a16241048cd70392106401a841b0aa6340c62a8d010ac6188c2d28601104a3d8c03e4027809a15fc0118001004a02c410b81ad00a232c466280271842000419884a5093a125c19684a1075e326c6828cd70ab23bfc0ce8e23057631b4680824918760a7411d8ac2804f00041968663057a15fc10b8025064e009c607829f00b639a41758c0b05922b8a013c001065a198c15e80251936009c03d90f300a61df473487bb1e7e32120d6c04d0afe008c00080b1042e0094372832d035a0af41748d04835b008c02680250afe000405882170dca2c240c28327065a) (ReplayFast.packedGroup 6 0x441b8488580224d9a309c0110c252206008932086630044198487b802248a243bc01125e121ce00892fa8a4b004429240f5802203d2436c0111b6921a6008927490cf0044937417f802205fa350c0110d41218600890228b9f00442e7485d80224592302c0110c091a4e0088692908300448b0482f802245aa33dc0110cf519ce00891728a67004433941e9802214ca00fc011003d07762d99292815b07740f48d52802302b4008827b10f5209e26281f0815b219c41380ac90571a5c9234827845a00420d5c1ab1c5500b6041802c904b16e401741d9a5d23a0473181d91ae5208e26d8481088920661b380f2902b063c90a480f867a066a062c1bb018a099a402c64f0b4e1942400c72d211d1fd691b85b319651fae06080bb003e4d8c9f342e7843200ec109405585ce0b9419a4009819a015400445cd80da17323eacf8303e11c062a6854b0e011d56007800b023d0b6e16f82db01b91ce69e691628e3b4d8c8ec471b81fa4a7a36fcdfb024635ba35ec36106520a5429c4625895a2662223c361088d0dc6185837088071cc420141d78e62075a013c6e9004d0676264819c87970cdc58943bf877e0f2a0a0c4b90281184609c8f0a8be30bec97f45cd8002434a248c7210921167631c8f3087ff139c1ff43f5801e0fd20f0c30b0be10166191805883931c9c0f0417b82f607222c5c5d5248114be0008c0e8a57000464f422f868a08ba292c0a12501071e29581c6888f4dcc9ad43c9a49a4b6a1b8c36126d10cc62719102865f50a492a432ba45248ba155c32b24ed094e19b916883cf0d9438e417f86164aca0bec54b218905e600082aa81eb0d94308405986620cba00ec75509e5006e39181e6802f094c6ed824f1d210046434943d003621a443d8059069603d42d985df0bc221b40bd8011002e05e413a8899110a219c19e84bb0df20074427874d06e60bdc03c821080b3016407ac86d04f22252079c6e5066901662d985df0bc222148bf817d02fe0cd437380030d7a21b400ec2751132219c19e84bb0b3a1be49e1884f05ee48ea00dc87b10d205f40bc805905ee0dc4079858b10ba50f412185b3014e226400d88450a5e14942f5873905ee0c1c17f844711c623649d5801d117103ce02c82f7027e03d407986df113103ce18280f281eb05e41e4405982f2016409f80f5079318941e440f580b204fc07a816e80b314bc292817d02f2162c42e943d0486029c2f5871b0a5e14942c5885d287a05f40bc8243014e17ac39c85b306c20d9c2e68059067a22622e6c8cd118622fc2e384bb1d0a1ed22c5c85d0b160d9c2e646f586d20cd202cc17b22ee1e243da892f129a3bec25d93ee803b05f47a8401b8022005c00e817f02f2006c37a93ef0cc612c425d82bd00b224aa3c4c78922ed026690b91bc805b00b404c8faa81d30a2407447c7897a39c23dfc1d503da3a323b6c80f03aa07ac6af471585f20a2415446ef86160af22e6c5cd02d91af61a9834f11d518f60718da48793004400d83c90dde18f405545cda23601621e4c17d02f2090c3774341867612f40a141198bf64a7a079c8ef10ba0cec08c84b301e624e447f93a30ed61fe441d893f0eda4f12079c34111ea03cc77893cf0ed623dc3da87f90b8e06d447684d30d7a22f21a0d3c7096603cc77886190ed60d441a687f9118a242c41d86bd1261046607a885d128a23ec9e3893481eb0d0424080590b9a0f2433f834110ba1efc02c830b05ee004400e80f50fd6198c361927f0f8e04643ea43c98fea217440087be8233136c00b801d05a21c5408c83c890030bdc19d8011003a03d43f586630d861d146968d2f06963c823f5c7eb00b11db61a88353069a23344a6876d12211efe17b885d067601641858911069a0dcc3df885c8feb01643588011003a03d43f5c17f02f20b02298c44d04650d06298834102c91efe3da876b263a24e22b0c3090ac114c602c853105ee173236fc17f02f217b615e839b057514c602c852b0a6217b4354830b0b9917b602c87bf061e007400b85ed023e21740bd81790fd6244449f894d11c21a2408186de8fd7016444e87c786a61f1a3eac0e512751f1e19d817f02f212fc3a2925f05991efe2e680588bdb05ec18585ed05e11e6e8318791872a000a3c5c4df22751e263d98ef710a21c5a0edc1db1825111639884448f030cf491e86f68ccb199418c8f2e8e8b4cac1b9434182720d0211fc33b047d1c5e8de9381225511c66c78e4d02463862056c71705ee45fc43d80ad10ba05941a0889d11ba1ed42388888815b1c5c3c4830910ee21a443d87450cc602b444c85c70f661ed477b8efb1d7e12242588fa10f022182056c87b0e2e1e243a282b70022006c056858a8f131d1438b887310f60c3436186b100b221dc448816d069a480444e84d10cce1ee43e881b511111e060b188908eff03f4232476d86c605ec0bf811519251d7e25884f28e8b1c5c1878059061a0bdc439887702de0a243a288991e5e22223a2d2210e561bba056c4cb029e1d140564753872a11523a2d4330dde0d9c952872f02d90d06373836b1e4103ce07983408e730da438dc17b02fa46ba38bd42b2786004400b80790b3a1bba378c4cb029d1bbe43d886904fe225236fce2503aa38a2129c25304a2374231ec5e9287917b60bd8017003a05fc08d9341023d07c626e81f08acb)) (q (ReplayFast.packedGroup 6 0x1fdc18b83150f291e761ba837906ee339c67190b0891f0cdc182831d86f20ddc00e831b063a42c207ac0f51115118e13f88e8804b132c01286f1008e475c1c9855528ad055636486cf0e0903d63bd80f509aa11841dc8375095a05542318cd5090e0f0c3ce8c1688c703d40aa84ad09aa11841dc848f090e118c3ce8c1c891f03d40aa84ad09aa123c3cec4f306ea0de43fb87f90fc21f6c232812308b9123e1db83bb1839118e0308fcd1f61055625684d50dc60de41bb90b081eb05541dc816f01ea1e743ec88d10772252426784b706f2123c2318401120a19fc3fb87e108ca03f4081891506c60c2c877446386f2118c79e84008fb312dc1ba83790fb211743ed87f908021dea3ecc4b7091e1b841dc837906ee1f6447888fd067a133c0da90b10fee200c18d87e10e9a220a3ecc77b099e06d41bc83770fee200c3f087950e9a119418d831501fa040c092837303c224223cec3b906ea0de44a3894f099e12b40da87f70ff21f843ed846508ba03f408180e71226078448040f58ef6227c25684cf06ea0de438f9221229a03dc331855308b61f643f08465020603d4460477b8772224a0aac3b906f20ddc09a84d7020223843f487470ef6055418e879d095a224a3e6c3a100f10ee61dc887c835b02c40d643b98f9a0ee2441c465024a0dca1f7c4c303e10ee61dc888309c211141f7888691071f541dc486f87b2130409c84dd23b2031c904861b055a11e4413c00309510ee626e889707de0ee444384c107b2209c44f80031106218c09c84a904f221bc8ec88a101b211e499f48a1a3b2031c9f881111e1e4822441c3b900060d4c1f7888701621ecc13f866710d621d488d889b0b8e09e443c8af910dd209e1f78887086e130447187cd8902223c3e688bb02c6218a2c1c72d23cd0fbe45f83ef0e52160c26f843f0a1a13148fd81648c031ca426f860b1e8e10fc9038579227d133625e861887df18041f7448f86ea0de43f386691f690fbe1f788971116220c41384b506f20dd43718377114204d426c87950fb2116c331845d0e6a1dd43b4873106a6160c247890701fe133407388ab114e1a7c18586d6904f160c4134883927a220c48388b6910713141f7894b03e2160e2c1889f110612044638933120e22ca463c509117e220c45d91fb1143231c45048bf87de225a441c48102c6218c45d888e8fa70e341c5800b1f991f36481885e8b07160c4318601920623da2c1c4811176136409a83530dc60dd41bc8377126612d43ca848f0f661f6407f866708b6117448788f90cc6037c23ac30b22210fbe1f784b511150fbe2c186e306ee0de41f784d9026a1e543e688bf10aa11d48954583921a1ec444d8883121a0fbc1a883b90e5a446c8a685b30b060dd41bb8905127a12d41f986010fa5160e26f914d2442154c37284c5026e47bc33782eb0b0612a4475c455002a0e9a3d8c37506ee1ec245dc4d711d5220e05483ef91fe0ee444188bb07de226c25e911b113e21d4488c3530c3122ee45d890d8772220e2168882917724341b5836904f222ea486c3ef0036226a1f7c37506ee0fba47ac3690035231e48388c68f630cf425d87b0877310ec1dc8863090a23d4270889b1217130c396850c920f0dd41bc88ec92070dd41bc888b11db12e447648ff91ee218a47dc28d259d1ec62dc87b10cb923d61dc886311ea23de0b1885e91eb21f444584bf06ea0de4476c0e5078e4c723f1c7e308c9239e1e392128fbf1f7c98d44f989f207a2458c485053d1336902891d263a22ca23ac37506ee189c31683f287730ee426184850e5a0a7a1dcc43b072a239c1dc84851136133444786e1026a0de41bb84d7020211d449e88b1097e1e54247876906ae072447a447589ae04d41bc837708ea23b2266c6e1098a143426684df127a250c49184b702020d4424748e7872a0ee4242889b0dc204d41bc837709b2239c0808933096e1e543b492131166131414f48e789b20d7c1dc848511361b84473848e91eb22ac909890c891f04d41bc8377091e1dec0aa43b987721c9c4a784d9072a250449088eb96761ddc3a388e087731c9c1dc84d9113d0ee639388eb026a0ee41bb837908ea222a1dcc351090a1dd43da815511de049c285837507723a9c6bb83c511ea3ab21dcc3bb0772360c6c588f58c6a1cc444b48eb924604d41bc837711d60d7c3ba9205072a2472477c33d22ed23b63f188e091d711d448c48e789560a7a472c5b923710fbe2dc83ee91c7137c393850c91c30de4080846491b305249fa80f891ab198c77d940c919f219c0b048cd84420a4c12291c71e3d23261b081b904ca1e2419482f72541231637c84bb096e2fba04ccef710a20262461c5df0e42453245fc37706f21cd2246c361226d01ee3f3807b109a12343e881b4917b019c7bf48b996922c8c52993c716990ac601f82b082fb163c0c5824502fa42fc112867103d116de2db9212916b01149d648af85124472456c3211e451fae39388de830f0a8c7e581868b07154c2d481e88a7b14f40f68582802300443f5471d80221c720b9c01102e507ee00881fa83df00440f742eb80220baa00dc011003507ce00881f29153004458748a58022468a44ec01122150cae008832a91330044750465b8022196a44ac01124f122460089286908f0044423488980224d8a0f3c01103cd1c1e008870686e3) (q (ReplayFast.packedGroup 6 0x108a068c9ff01d60316a1181ab0e7a26cca1181ab13fe021c4c0827104f627244cd929b0c1e476406380c522a2047c1e480d10de106ae2878a331462021c4c089ff067a144c517945914324e140d54513810e49644c041dd896201f40ee90ac8a1f28c4a1180871302143c4ff833d0a2628bca2c8a1904f227241b391d9018e498c0688221017e132405387f504c6090c21480691eea3efa289c9ff2846021c4c0942125a628644e48513085210ac506859906a609d44cd85170b66192c2fb871310aa216c77d874d281a198c8fc866713b9145e19e807c8a2703d41a9833d0962223427a92f90fee1fe440185ff0bfa09d44288efb0e9a266c88a940d27de0dcc32986630a7e16cc3e291f91072277417c868c8a1f28c4043898113660d1c4ff827f145e09c44e4929b1432170c03e4463a4d206aa211c069023d0b3e2ef84eb0272395c26393b907b210e4a208fa50ab202941958397072108c60ca90ba843f1dac9098a22832b16647bf4153a3de07ba054c7271e9102661a48194810f02640438135145a02a40a989fe832b1dac77d865d032a286209ac1512139041613c8a2e81d709fc5174099936627fc043827f145e1c9408289c91e92021e4ff8087139228cc04c87b301d627741af866681d7021c4e480eb020b26cc13889fe81d7021c4e480eb256a0412075c087139228c40758105945e09e44ff40eb810e27245198099108a1ecc1af80eb12ca508450c84bb13fe0cf413a837327de4afc4cd82f7251103ae04389c914660264422876923e646e404885b32562266c13a89fe810f28cc0828135136608c404389dd026a26cc19f80eb13fe09ec4cd82cf13de0be43c481bd105d04d604389dd01d61cf410f8a2e810f021c4d98231257203aa043c6e501d604dc78689ef13fe4ae451782ff010d04165198a31026a26cc4ff827b13360d1c08282cf89b20d7c18688c9254217dc1948713203e21640598779237908c6517827f13fd05ae1468309254104d65188a33026a27741a189ff020a08841af83611dea3d744cd87b306060dca09ac9ff067a03ac09b817f020b066c4f740eb92ca27fc09a8a3102d6277407589b304fe09ec0828a2f133628642318ef710a21c5c0de872b0e0d03ae09a8a3101d608c43958a2e846305ac4ee821f93fe021c14082f913363bd44f740eb826a28c40b589dd13fe25948f38a19097a288c07593a3059a1da417b82f9043d05ae09a8a3102a205aa082c35f084645d404a810505ee1da410fd3ab13dd05ae88d816a826b25944ff833b09b20d7c09a89b30442087c4ee8f090e2617dc794835f0eea1ed48de837301660be4134836113dd04d64b289ff06760d7c371813504f6123c4cd8ef710a21c5c0dc89ef25220b3c8dc82310f51087e19d84d906be087c794899b10aa1dd43da8711271a0dcc33f80fd05ee0bf486f89ee891f12fc3b48845028a46e2231c7692746288a12ac4b91445087e1108ef503163c544f79215012216cc8f68a310bd228644ff8105897a0d7c3e3920d28a1021e1268351050209fc4cd89b31dea08844f7808713ba062c78a8091020a48544b285b30f8e00bc50c85e91461041613f89b304420a044cd824d1dea27bc04389dd1e2a13640538a1903363e8419e8ef714621fdc10f921d1459021e26c86e306a204d419b828926ee45dc24b85f90f66041477b87a9010e46f210fd0fd145e09e44e4828113363bd44f7819b066e072e88d89dc810f021c10f415382a628c446188f5145e06ae13c89c882a705440a989dd03921c9c4f7811d01fe0bfc719830f13363d248f789c9039606aa0a9c33d0dc20d440a881c913de0be414491770f663bdc3d180ff05a6054c12a81a90166451c303445b82c6259207ac0f5027e1f6220ec33b258d0dde1bb81e8843f087c82543fb8ab20e2a1bcc22711110dde227926c81ef1c7c07b4375860a199218ec4e71082058218dc60327dd0c5678987148147118c8ad841d0de1027604e80a3003d0bae2a6854b28ad03d607a82eb0ef60fec18a887d09620de41ba84d109e61fe43ed845b0cc6200c3a6850f01be0c742e382f70ebe444443c4315923212c41bc83770dc61344858831509e61fe477d86f710061d3418d94430a36145c289848f0b8e20b433643fb81ea223c44d82eb0ef613441fd80df0a1e222a3afc3530cce21d2231c0471dfe443ca2b43fb90fa1d7c42f877b05d61e5493186f109961b9426886e3026e0dd41bc83770f3a13cc85887f90fb60feca2b866308b6118c49b43fb86ea101c1fd846f19a91e56175877b10be1344371837506f20ddc3ca802521620c7466a8c6708e6049463f475f90be0bac3af877a8f3b12b4445475f89a21cac39b8795004a1e72287c37506f212b428781b4883b42bca2b43b9869a0072175c85f01ea0bac44f887d11360ee4449875f083a1ec4447869710c64804392889690c7450c46547b1885e1ec220ec75f111e218c4438697248e4804392836b09ca12c4373889704fe21ac93180df11064fbc2d980a724c6132409b83d925964ab42548411083a0924228804702263f42441c37506f2212c3ee845d11150436228810d01de3fc2175c2eb0e3e227a175c89f244245342a982eb111d1d7e269875e8fb30ee40b74795895a12bc494475f826a0ddc1bc86e109621cd43fc875e863b0de41bb84f3063a) (ReplayFast.packedGroup 6 0x487421787fb11a61d9c4e080e7076609b44f343b385f60bb6989812c83ef019426592dd26120e7c3ce406583ee01ec277816d07660d4c26881f7072a0e740328a29143e284c41688030e9a2102032c3b303ee0e748ab833d06a613447cf858500fa0074401867f0b660bdc3a685c705da411408a92cf05e20194194829301a6091a176c9ed05da274a1d9c1f709a20e748ab89fb072a27e421584f50ff20cae77d87e683ef0e541ce91570656281c51f8a211456285419e837d085613dc3fc87fd10063bec3e4874d118a4afc2d9866323f2268c322898922ee07d40fb83b28c8b227c1d2c5c713ed0cae84e8395073a229c8ab84ef113e19143ec8a29143e284c4fa837d05fe0cac4418eb31d2a112405e830f00fd0cae322839d22ae0e5444f87d913ea0bfc50f8a1314520df40869309114e13bc42f8449051e0cac4e7858d04ea26840c5830f074a477474c80d3207e225a441d1570fb2218e5148a1f14260df42158ea690bf455c3ec8a29143e284c4fa837d08560bfc75586cf1d251f667cf88030e9a1fe477d8353067a4afc44193ee8c8b0e541ce88a709de27f44fc89fb06fa10ac42f8eb31d4e1f6439980bd0c8a3ea4431807e913f0c2c47d485f873a0e5445389f908e61f668ec885f0fb1220e1b988818b66198c8fc94169083199c4f1482186a60cf4410842903b91f9e4fe8a050fce27523abc87d02d901ee51589e501ce28fc515807b13c9179e14682f4873b13bc1ce816c8bab179c2ea81e88823220400f439d882222dc2739263014e132409b915901de21040b0832307ba22541d2839d2612227c1c881e90baa4a7444140b7816e1d5a460c4b1095a28a245bc4ef02da22dc208d263014e132409b8410917f11ac83148bb9346263c1708992916f498c277816d22b203bc43448b38cee395a205c40b23d2103a358c2c10d620aea3bdc30f0ef522ae7098e47024a3a7a025c07f0095229e8ad832e91430004976489f86460664121489b86a60d745b0489784860ca4a1f878c90fb026c43e4893873e07ba355c6910d5621d2447c367119d223617f83051719222e073807a910f11443c884a88823139c1ec8395000612a422784511ef610442f385d5073e07a2441c5ad0b1521060898159108222067e883dc90fb0284420487984424b4243bc0390de121d63ce945690d7113c3304863814206341254861866e4f5a069c09b01a5217e984839f0657173c1958593249d216e03093d090732f345e387e7172120ce25684af156520b62158f988d830bec36044239fa2108a3fac9bd04ea263a3a1c2f9132114763a1851c8fb327045038a0313fa134446d84311f223e6216ec2dd0d1a181413247cb802a002c07c47c582463802383c1251c99001e265800681af035c131468f87b23e9444044918c163d1c8f784910d1e218433d93f88d2b4fec430468b83820caa309c73d02dd0e068f0801e81a7028400f40078d2a0da409b86e526aa1c7c0039221229a19bc33a83810c2642ac34580d30532516c37840078e3e48847ed87070cde001a34ac71f27f607bc9f180078c261a5400341538e3e054a3d8c68f0c251eae7c5871da70622222f2c0e70259157e25984af14d909b61b3813704421a3437280bf018e476438e8055014209b401286f1110a011417586750bca157a3cec5e50ba607a20dfc30903160a340df8f6e8f2b0c3433b922a837f1e340df92e723bd0b5e16b88568f13148c7bb477b83164bdc10b475f8e624c9238cc60f087e06c238bc59b0da91bee25b93ee8dc314fc33688330cc91a363748f808b932e1413f8b1c81eb172440f868c818b03141c8400981ea0022346c0f50f5519a607a87c48a3b03d428e466581ea1f2a303c2231111180e1a8834f152117e68e0910f1ebd17b6242932c8bd312dc33486fa8a37000c831451786ae03fc072901a8a271304220848511c5143e28585071d65118e1498866851f08841b381392446495c988860504d212740779283051e1284a13445ba2b20a34185911126fa0fd444a88672705108e1f0930c87930d3c30c42e58686516212ac2ff24a1072e14691008357173c466409989d20262082c71f27f60262068c4c71cae0f642f484a90cae4a7483585591ee20316007845481331c643478876810f02642898087018a2722043ca2f013227fc043898124d20952062c9ff0132144c0824099810e260404c8a3309a228b40628a3102c625944ff8353091218640e540c5946603144b289ff06a606ac17b89ff01a226cc163830705fe27744cd89ef043f062c14685ec818b026451984d1145a021c0b189808133021c4c080c5145a026410f8a3306d6006a10fc08713020314516821f08b5095613f89b2843f02640628a2d13fe0d4c88d89dd04aa186204cc08713020314516845b1462031451689ff01a226cc04c8a33043e28bc04384631301087e3c589c9069e07244f782ff035708fc5114099835628bc1a980d11366031451680871302026442a91130e2627242fb8f4c8357021c4c080d113664b4c4e480c5145a10fc10f8353018a28b442a87130bee09d40d8899a81a309fc51781771432021c4c0929b219903160438981284606ac06280d113660b9451989ff08c628ba172c9ff145e0d4c09c837f143212bc21792f9281617dc4e483670442476406380f304da03ae17280d781ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f60da8f3b10911d961ca876492770e548c5442b885600ac1ca89ac927328fc88f89ba926f2afc88f8a88926b15dc93d4933952a2a02498c66f03d10cae1958956925f25b404a89ba925726ec1398a3c80f701ec015944491e30ce419e8b4c91070494527408f9fa2023a0bec30f02f901ee1f1807a8243404409046958c6623c2274c71f0d29001e9538006820b13a408245ed8e6217b2390c351110512463908490925300ac04343bb87763fea415c221203d17368df85cc8ac30d842b041f386c207ca3a2c33b0e89125e1a88496838f21b40e3449d86ce127203dc39500f610ac415802b2332270a492c34f06a62742490c02b135d2476258833d003921de19e833b14e1077619e81dc90c70c1419b801c905727ec03d87cd872a10ac4fc45ef81c6406a271c4af095a2faa1a1c5b927dd09ae25984af14b101ee84e8343005617bc4e7807b134a271427189d080f717bc1a1807b113e247203dc07b04d517be0159445105600ac3e685ef10c613443f989b11116227c4d348638056480a2f7c7cd105612c401585ef0686218c3da87b91df61f449f784f509a226ec2e18a2090c709c4064482b8bde00ac1a194128f9b00ac2f787cd257646823e6c02b0bde01ec8fd91a08bdf0d0c2f787c9940e134450286470fe627ea323c02b135517be01591430eb10d0e2f783430c8e0d4c26887cd113e2df427a88030e9a1f223e6c02b137e26944e282ff06722912323c6f513a217be1a184ef005605bc2f791a08be71ee43e884f68687270437a84ef005605bca1c83430bdf0e7c4174343868617bc4698a028bdf09cc5ef4587812a26aa271c4d10fe5112619c92c687c3171c4f94343967a234c5a0433181220502064c0c913710cae8ba89a485d74c2433c81e88457056c7f941a7834e011402086f082b700dc43b407b872a01ea090cfe902e501ee03d8e5f0742248405e807f0b360c3c49140c98b8e26a203dce5f024203241ca8003074200ac277816f02da057403d84cb20c61f3492485ab28ae1b0c35f892480f7048421284ef02da20ac20d83a1072a397c0158733066209bc32589230b6650a4367807b10c601f41a18b9282430e841ca8e5f005613bc0ad84490c8e2494277839502b611243959157085205b42c3882b00560bdc48e807b09ee0d7426887f90656048400e415b87420e5472f802b05d60cc449284e30b0e109c1ef82eb0e5600ac1ca84ef02da0cc432585f30a460f8411590a92356000c0ad43318b3609ba175c02b09c6161c21383df07c208ac40d90a909de05b4415816f23560e5400183a11cbe1ccc19887090bde148c175815b124b248c137415b8d6e1b3c48f83ff02b64ff2198c66f0cea0cc22c3c5f71242182c39591570b0d248e10990d70431161e48e858700f524860158758923f1adc367847e835708840d54915922a262248dc03b123524764e789c7111626f248dc0390f1a4b7a0eace8b03aa39d248cc5fb2159231e4cf898d132e268c25788c6922f17ec2c34915a63227da489c0d3029244c2487c431144d24367b59219048924260fc81df1d19241e0fc81eb1cf1078e93180a703c524163188ed084a33b4c7238dc11d963a1c0848dc70ac609448cf461f8b4e15b431c861e9207384c72381231b1106ae0e181ab22fe0cd20d5c295038a06aa3e1c4e50f85240637485d50fd923fe9d48ea28f8b1f1471948fd8442441c78f48fb8a3e428a47cc3830bd523de4788ec70c563b32478c6270c623b223c3c13b0f0d23a62d4922491c340342544853831649c478a455b90a6156a0cfc19f1849234653f8a7911a629f20f1c24303c6233e12385570485045e0e1811720751f3625093d90669023e00f80d3011d185e1ca87cc8593185c16448cb8f963d4a464ca6717a6484c5ee48c7885e234a209c413036923165d48ba706fa2e92461c67726ba17d2326c64f0c9a16342e748bb851a1a7c1b0830b26be43ba45bcfc50eb5229e33c85930db9225e4f4842b13d50cbe1c58559065d220e1a9834d154d217e1bd840c907f198c8fc482d81ca2fba40cc59727bd1f661fe824a8eaf1c9413547438442206237ac71f04d51aae17f941c8d370cf419d8a768c8b27544fe895d278e2812292c5251455179e20f846e8a4b25b44f293c7147d146619e833b12d51046434839c881704ec9a84249a10e09221d9c2f90a3100ae0159422873b104404f801e860747244b180e313b50bf61fe910f0491053637382210de902de1ce926280cb01943a1898e80cb0c0c17e89d2805713bc0b6802b00ca1a5c92384251f15025e123824b008a3f42015c065228645041d9839509de102c931822d08921d94239813f1c1a3e0c0a6815902a236f4a308dd50056020c741809700ae02da205c757029d0ece34b84e509de11e40b686e7026e491c20f8f66873b132405383d9081507de41f85e680cb07dc515909d073a07dc51080650e7a28f421784f710061d343fd87670766281c29289e5066e0c14073866726c204b41a789f7050203f44e8878f1175149639e8a3d09964b74984810d0f3a0a0413c89a313a2062c18788350b1e14921d9c4cb0d361aac0f741f7873a01941d98353289a42b47cf88030e9a07dc84e85f70e7a0d4c32285fb1e9a1f261a986671379191633389e0876713bc0b681f713aa27f41ce89fb095e1344032873d1406) (ReplayFast.packedGroup 6 0x25e085823d07e612bc03d8087284604dc04b8a3b02fe10bc47840979f3e1fe477d85850cfe0a9c1a984d10b6a025a24ec607216908f61f9810b06a61344257807b010e16147cf86890ff23bec11e89f5067a503437c88810039091e77d833d281a1be400e86630b660bdc8fb8a55148d08f604384af0b0a1a1434082a70c42091c2df8097130e0a3c4e74097851a3e7c3fc8efb06a642b42fb85850cfe0a9c268833d281a007433182f7060e025c88283f527260af411e898d093a25ba2dfc28d095e3e7c3fc8efb0b0a19fc1a984d104ea16d44c389a1037e0c2c94a921f0dd21a2a2dac24d051a0cf4a0686f9003a198c2d982f7012e441415e87ed047a3dbca0f4247851a12bc7cf87f906a6134412385b5130e273c09c817e8b6b12bc7cf87f906a6134419e801d05ee0c1c2da4247851a1dac13a824712d626841858ef103164bca123cefb067a503437c801d0cc616cc17b910514aa254a04bc33d281a1be400e86630b660bdc88883f5048e025c191875b00d243ba2dacefb045a12bc19e940d0df2436414186630b6a16fc3cc9105114619a2309c5b303550fce0858353095e01ec27788211082021c2c290ad0d1217dc4e983f30c26278421788d3050226f49e9898e87e70d4c85685f70b0a19fc26889a707e609c400e89bd04f60bdc246898e90830d4c26884af10c5208608584af00f613bc7cf88030e9a0b84410873313c612bc7cf88030e9a0b843fc8efb0b0a19fc1a984d109de0d0c19e86f7003a198c17b83070dae1b54577859f090d208608584af09e301ec7cf88030e9a0b841a984d109de210419e801d060e263c2cd81dd27d62082085ca0700f6021c25782a7021624ec4a184f1128116ae7b7830b0b563d6c93844f18dca01ec5ed8087095e13bc4d58979140604e4217827309e227043fb88512172279c4a591d9044e05bc088889508e9250649d810b00f62f6c4a049439276042c03d808717b612bc15389ab12f2280c4ea842f04e617c427889c113ce1fdc3f0827d1326031c8ec80fd280a19fc78889fc928326ac5018943140924f61468309255622247f6493ba846042c03d808717b612bc27987f91df618fc95c84af09e61fe477d863f0fb6275495b893b13f9108e4d5917512b9042e257807b010e0a9c5ed94230216108a466c879002220aa211c137095e25e4501842f09e21fdc3fc88511df642e446d89e7138205fc13687e6821701ec043873d095e0a9c4bc8a05119a275414789c106ba510c33f868913ce0c2c146836321de4b9c088810b111221a421148cd902e27f20d5c22106c604dc78f87ed013606ac19a82630182233223ac67708e924ee33193e8862f117418b91b4925b1fdc3fc88511df642e44d4911f13e9119e3448466924327cc46d89be87cf26c43ed876b095e1134072814122be0f9c22e48f191a6273a44bc07b010d1f361858677252a4e4c349888921dd0d6e331914e8667447c54242a786be1d720c0c35b0eb903260bf833315f101ee03d91410f9a03244c088970302248419c8a2109a200ac44184ad09c609fc5a441818192508c3e6802b130223c444b807b256e20bc95c86630cea16344048117034e0dcc3da87b90f3e1f440c084ad09ee3e7c49d418190122ed45a48b9b05121c54153818101be2c343788609037a5042478c0c90f9a260444b802b11e2455c44184d11441225e1a9834d1779220e00e82ff13d5191e21884f683e70c1c1828ae8822f0c14323410f8d3e0d8409b830b03e60a349848945022e1f040f4810f06e24d0c9bc801f057a089c450480986720cdc59147cf86a209523e6c0c913f51dce19d84b309a60d44279801d11061dca3e4c7f910061dac3a6931d11ba0bfc5da476594c62f3c59c8bc709a224f2355c7f910061dac3a688dd05fe2eec599814500f9191e17f8b8a8c3b250453545e58ff21dac2e1c96121a227622decb8b22c62982215ca4321a22a621dec47d08e61b4a19fc2fb0bc9032684e807b0192187406393568193032449d833f00f64274064842b067212bc9f883950d56225a064c33f213a01ec06493f10b8600ac4dd40c981920cfc25784d109ea200c3a689810b7a0ce413f83bd0be70bfc4f945bd867e12bc064909d00f6134427a88030e9a0b8497c85f7005613bc4db89a7018e05bc140898b061e26ca064d423067e00ac84e84af00f603244c085bd1376170e4fb8339069a0bfc2f983728b7b134427a88030e9a0b842de8339077a0bfc95c89d28b7b4ae44d343f386720cdc4d340c980564fc406489bb147e27dc2e191088193505425784d109ea1fe44018efb0e9a03241de911f05fe27d219fc33f0eca0cfc84e83f300f5045608a892c87e7191c25784ef140e280c26885bd09ea1fe43e793f113ce20242fb80c7272e27f41ea83f306fa1f2219fc7cd067d1f261ca89f8867f2604a1187c9256e4ae4331864713361e7c4f389fd067e27524d9c36704d2457419492ab0639266e3fc84f6930342749f8807a92cb0cf4a2c494f8aaa156438146098c124daa4a6c22903d118fe31f8a0492970d847e44949953609fc54147f38fe60bfc2e3927d26c11fce54287f315490cfe17d833e928f00040d549458616437a19fc289067e4fb22f7c4d30e9d0d5e07f83570bdd250e21787f28d8326e44d489a70d8226c24a0ca5d0e9e298249fc76b1091)) (q (ReplayFast.packedGroup 6 0x65c3fc88030ed61d3498e90d1258e091c5d183571779091e43b819710061d3496387f90ed6434498e8efb099e0d4c56b8585215a0c1c340868506960f9c5dd82470d550f9e77d8353215a0d2c1abc1cb17d90d2e4798ba100fa1bdc2d286e086872fd45f984d108262fa20a2c07d0ff21dac0a24333800e27ea11ec6e306ba499c3d786810d0a08f218bc76b000e170a0e5c30b03950b9653982a714850aee081810115390a3e26983568447040c3448f1082d3183c22340a18cee47f4185828d0bae172c99c86930e2d025e09c836306160a348889393057a4a5c94a88a10d261272003c4af00f605a403d8097095e0a3c04384cf032e1fdc3f0800723b239ac07e867f08d1001e04b8007014201ec1118758851f01ec04b80072846028411184af051e133c0cb87f70ff23bdc77d8b3b05764d5438f83171e9249cc54642bb895e24dc21783430fe648fc15d428f85ca1bb438f8f49051d0b9617285c70666172491f85b509a62a8a199c27104f22d3a18bc66712910b965fe827f16a1088e92c8725095e4a34248924324e60d2c0b484af0446065c3ae87f91df60aec2e383328447088c2e38b3704e22da215dca8b04e224ca147c6030cce088c9aa8b2704e22d6a111cb5104e22e1a050c4af00f602840b4c7b90fa2065c04340a180f6025c0039423213a496407b84af24d2021c26784f30ff23bec05089cf24b2021c07b84cf095e13cc3fc8efb03ee028693486e7095e16d41a18169037e2e0c1ba8b5c8137028404d8889111d07de13c8a3a837f1b9c34c81bf03c215ec49a924682d305a42da4197899e13ca0b4c34f04ea09e4333899f037e2782085c139212a0c2c0cb9270800f001c04b807b0216021c0fb9355095e05a404341f7895e133c27987f90ed6108a0ccc96322ea26c20c0c103020225da085c007012e01ec085909d010e03dc2578169899e13cc3fc8efb0c7d042e03d810a809b07ac73a4007895e01ec003808713ce133c27987f70fc2040c02689fc8217021c4ae873913a9001e04b86e709de001c146810b1e1a184409b81688217001c04b86e7095e01ec0858087138206044bc81bf132604bc13b8a028217001c04b807b051e12bc26784f30ff21f6c3b587f7051a025c1b2812f033207dc09c929704460aec0858a5714ce09dc52442bb97a62dc413b8afc84470a341b2830905c907de25784cf09e61fe43ed876b0fee0c5c0858aab03022dc20ccc12f095e133c27987f91df61dac3fb828d0332065c46481f714d216e437986630ddd07de3ed876b02162f5477d876b2589066625782bb062e23945ba81811559065e0c586e71ede088c1b2828d02724a5c0cc81970d42222492381f71f150c5e52b818114810aee5bb8181155d0a3e146836514ca2dcc0978bd7051e2f648498139252e0aec13b8aff05cb441429986a503823df215dc30904ee2bfa147c42f0b6e2f42097c3652591001e04b828f025e225c26789d5213a183450182e5000e2812097c4af00f6021c26784f30ff21dac097428f812e12bc03d8087099e27044ea818112f24edc96b8a050e4a0b94501412f92ba43444ea410b8266113498d814101ca0c5a079c2271295025ea118097021612bc03d80f3025e021c26784f310061d344dd844913ed04be25783e7057616ac04389f7099e0bfc08184f3122a00743fb87fb051e0c4c19e87a30ece28f41698a3f025e04b414083f28b570f9c04389d113ee133c17f810309e600743fb87fb06260cf43d1876705a628fc097812d04ea0fce0d484cb00de037c4d1877b22310aee1f3888d095e021c267801d066e2792079d423012e042c257807b01e60aec1f98087099e13cc3fb87f91dee3bec59d8989137624e43728f6f044e24f413d89a287e703cc4dd827113a10aee03d810b012e508c07984af010e133c27987f710063bdc3a68b3b057627444c489bb04f6268c13f81b926fe28f215dc34f04e2199c59740f3895e021c26784f30fee1fe477b87db167603cc4c48a2b0356268c13a828113a20a3c51e41ab851a0c240c582bb268e4412079c087095e133c27987f71dee2cec3fc8efb026e0fcc1b082211312279419b85ab147e03cc14981ab147a0a044d185bf90f2219c41541ab8bbe06aa2d5d3c90df2184c51e43f3810e12bc26784f310061d344f289250ccd0f9e1a689f686570a341b1813901e6088c94b87cc812f0fcc08584af012e225c2c28f9f0d120cac1f3892d13524ae413f89f287cf12bc7cf87f91df6161433f83e704e209fc88f827b0b5615844cf92b9134116ae4e792b913990f9e2578f9f0fee1f842c2867f054e25c418590b5136203f4026432b895e3e7c3fc876b0b0a1a2419589a922ea256a195c4af1f3e1fe43b585850cfe0f9c1389175065609ec2b0895287cf12bc7cf87f907ce25521bcc6770b564b72145c3791edd08f61458664812f0fcc0858353095e01ec04b823d010e0a9c2c28f9f215a1a243fb85f710a24ad44908f4d12ed0d060c58834847b025c37283f3021612bc03d8087054e4ad411e81371e1a0d040df88c704ea0a044e64341895e0d042df842f0f2a23422dfc79514f90d0613a8281152508f62578f9f0ff21dac372823d0f2a11d406f834112a508f613a8281060e2b5c57c8a5a812f134408584af00f608f404b80870b0a1a244fa896513e516d619e945907c1) (ReplayFast.packedGroup 6 0x9bc4dd859b0921001600289f3000a12344948758800b49642458469000a0c1c13689be892310e40ee426d896212440cb87f91df609c4136940d132226a42d9883e892324a413889a8800b001c1f18b6d09160cf48b883730f661ed43dc88511df61f44a0689f709a200140da8b6689174964245448d899e0d3419e84b105fe0072245c48b067a12c417f941d13a1122e234834d0962001c17f85c707c645c43c087b30f7221443e8800505fe0d34245896d047e28aa245c4b10b8e1ee43e88197010e0d3417f91710b66001c086847b8992478c23ac3a10139001629f84b109a21c4ca2e84f5036a194c3368831103e09c4002446993a611a417f833d26c21ee43e884b1032e24a423a8b5f09a206d45ac447584e22cbc26881b5164911a692c89e088cf3ebc6c1411b80d6046a224c1231c21111e2b981e884471354111442fa59a4e6c38a442b869607a21f9c101253d069e2659121034d0ee6194839b852214e2050c72b0141054e37e9338820b165c0c7821a81f71c7c9fd91ef020a054c190839b01f624c4381439b8926174c3ce86ff09d219821bcc5fb0ffd0d5e45e842686970d840dc830d0d264f52199c5930bb619420c5c18b1e2a214c1cd878c862f4a2c37b429d8c1606c2147c3391d1109ae20a847a83cf186c2be812f8836099a085ce991b720fac74f409b8e4e451203dc6970fd5001e0f9810b000e4d54a114007800e287c003809b00f6021c4f584b1032e200c3a685c713f5042e0f984ef025e042c08bc0f702d9042e03d8087099e026c003810b17162e845c884b1067a045a085c08713d6042c43087b90fa209aa097c09b03e6001c03d812f03ce021c147867f0e3e48020f3c00700f6021ca17829c825f079c097428f899e0a3c5c58a5d172212cc19d8117822e0ee2147c73914c2298c081886122ce1fba0f3c09b00f604740f980070e3e0c5c267828f0102378c0f3861d14850c5e5db8ab5173a17bc5f441878a8e061a147c10302022a82097c09b000e01eca17812f032e1fe43b5842b263216f2097cbf3176e29b455a828f1739042e5e48bcd1722205c5e3409b83e6427404d86e71ede04bc34c857b0216491c12d875881374274a1181f301ee026a172c137029a0a4c2df409ba13a508c0f9800700f6021c8ab81970ff2200c77d874d1072026c50f826d89624fba04dd14904da16cc2a084ed026e053478f8293013509b61368b9f04f22d5a136c667069e2712135d157032d04be09781f283cf038c0728b9a82170c2c14681390216425411292950ce2079a0f9c007144207cc03d8087000e27ac12ac4d106b21a24123848b288507ce0f982550dca09ac265889705ca09b4195837884db07cc12a800704d6225c1728333062e51341a98197215a200c2fd874d05c209fc5ab826d16450c5e1a984d1173e0cdc18284e300390b9600389fb06a60b9423a80df06960c5c4198585215a19fc2fd8a8f0502158453d431782020a9c335929f060e17ec312816b16f90b9600389d9079625f2135c35704aa07cc003826b06c60b94146830b06561d945b588c30c5e1612172c00716d60a762f2819684d7134418b83f308ea037c17284b31486298c080835f053a4a7c18385fb0c4a05ac13542e585ca0a9c0cb8a4f15510fce1f984b31486298c1e58a5c87e70b941538aa912222a621abc25503e6001c03d8bf11792157c53683530ee6186413c8ab5173a2dfc8ec828d0616230a1a5cab709c60a9a18bcab714de12cc1534255a2ae095400381f300f6021c0cb87f70ff2214477d90b9062e0d2c4f98bbb06ae2e9a1a5c007032e200c3a687f91df61fdc428834b11b60fcc5e68b810b0a0a04170867f162215845d043f3800e065c3fb88510ff23bec401874d0696236c09c81a106ae2ce45b7817f000e20e21a5c4d117962fdc1a9833d0b0a0074a0682e10cfe0bdc331834b173d0f9e3318096862f01ec00381f3010e065c3fb885121721fe477d876b062e29845dd8bb923e61ef48dc88db01222ccc2d98f1f16c90c5e00381f300f609540438a1f000e065c3fc8efb0fee214409c8a1d11b6068418b81cb14a605fc52c4255a2ae095444b435786a64fbc31390ac84ab0a9c003897c83e751340f94247a172040c23341f386ae091c12a92b907ce0d4c2688007256e20bc39e858d1012007444182f703e607043a043e7a57201ec04381970ff21f6c03d8007010e4adc5e3866327d22e4212ac25506af001c51042558666091c003807b09e2095404381970ff23bec50f85850cfe0d4c2688007067a503400e866305ee220c1a5c13706c60a3485a809722224e4c15e88891142089ca22425589e20d4c268800700f6095415381970b0a42b455c87f90cfe1a242fb833d1df62a8403e801d281a0c2c2d983070cc629ec24691f9283109561a984d117e62ad419e8255176e0c2c5f481b5124e1fdc9d58b7e8687215c3a38f10848f2dac199800700f6091c1a18a6d14e6065c1a9858510061a243a68a610cce1cac52e92b501410d0e03d80070666091c1a181970ff21dac778882d0ff21dac77880df21a24c745cd84750f910d0e5fa84d106a618645ce872b256a02845f487c90369091e43b824714da29cc1728a71099e065c1a9858500fa1fe400e86890b663bec183830514c21bdc5268a5d0cc63f648fc8a5904e2294a123c8770686))) (q (q (ReplayFast.packedGroup 6 0x13241b381390cf219c4042859f0b1e000c0f490ab07b613ac15540858cf2054c14d80f500a6508c8ac84c906ce04e404280bb0182057c0ac8867112a4a6406e8899004e1f0424f819120660f0c42386da810b19c414d80f5021a054c04286db0d524a3c9b54085853603d41b3815303ba02d43388679099204342778487010a084c10d81bd079e0f3427c408589de0a6c07a810d090e0d9c0a981dd0ce219e409c8001055e42ac1e181b680a70a6c07a83670272508c8ac80530442029c9319257114203bc12581c70ba9014ea119159053603d4086815303ba0d9c042805301861b5412a910c81870684935832905224a3c1344053853603d4042836702a219e433880c30d5a1b148ec824d26b2035c02c93910ae2014a042c0bb0182225404240c3853603d433c81a3032e4762045c0c30115065e043829b01ea0d9c07e815926b24b0c3c6823101be065a12ac329288e49aa0a9c29b01ea13bc0a9825503c205bc0ac91590f5509560b7845b0cee1cca0a9c29b01ea4e140a94197932649840cb87fb0ece505c0964153853603d4277942309924564399867725ba22cc2f1833109de508c39984c925ba178c2d982cf014622cc33b91590532118414d80f506ce4e0c1dc8153061e50ec1fa85f524ba06ec0a4825525c2476212ac5f7099208642bf8fbf085213dc3fe87490c6e27cc12a8a3c82a70a6c07a83b902a6068c17b82c102921bc406f8345080213dc4878a0a868b1fdc3fd88510ece072c0968131020601c44f4433181760304a1d889d061e068a167c29b01ea031c14c8461053603d41b384ef284613248ac93830e6619dc96e88b30bc60b3c18781a3113a005499f91d8859f19dca1d8153037601d49d841538346054c938839a853313bc14d80f5010e04340b7423d872a021a026c04d1b1d08c63aa9091023e01a473f421da2b249920e5c9912172268a0dbc1bd0b22086206bc32901ad064606080bb06ce04e410d821904b2064456240b587064dea029cdd71b8a3b8474580530106015c2b580b5036d06fe11383dc821b0d9c086915910ce4e0c18e41a18a46147c35441958fca35320bacabd15760684543415d8112007a0a2c439212d050e2dd834706f1028695a80a081eb001484e407d83561d62002c07d000a2702068c1c10045033e32f829880fb01f400289d481871f1409481271bc502f610982e72801022e6a88d73024a3512042d29926e101f603e84ef02de0dac248802b037e001c8ac926301de4cfc439407d80fa0014042895d0916001a042c007140e508c8ac80cf010a0d7400392af215a17dc2649159027213ac1ec843901864c9c155801501de06540a7815d02b2037425083350116425c32483bb0179033e503835d140a280c2588918818721a49934085a612043427383e680fb07cc03e80cf010a030c04384b310761fe43b580d1068a050c0728a2a81a3033c41d87f90ed613ac09c86e5137628ac19880d081870874043408587b213ac1f184b3026604e437184d106ba030c07a86ed0dca131c25490ad24ce13cc22585fd0bf61fe4858876b0fb60514340817501ca05048a7845d010a151427d83d682eb22cc4d8414592522d3a07ac35d09a212cc04390ad24ce13cc2fd86890ff21f6c3b580f52426072c5df40f597f22d4c5e180e506b6025a067c02b125600ac259835d018642b42fd89b681870d7426884b309e642b43fc85fb0ed62124513407d827e030c0028145019e021c03e8175087212cc5aa883b0bc21fe43b587db17f61134072814108ba024442f40c389d604e4167847a80fb0d74371862107c612cc099808701860d2441d90ad24ce01f43fc85fd0bfe1a0407a40c386ba10e427584b3215a17dc8aa80c304622cfa067c4eb027e04e4116847b010e033c10eca3f02eb4f3c51540cf827204fc275822d08f6021c209835d0dc608741a284b3026620ec856926700fa1fdc3fc88030bfa1a242e087a90ed605d411e80cf0285104e043883b0ff224fc5144145800a281c2688139027e13ac015847b07c6227c0a289b9095e104c59a44af86920d7426886e30c4212cc09990ad24ce13cc03e85fd0bfe1a0c3fc80f59df605d437b853f01e9127603f8d88828b04e409f84eb005611ec2688a05068a12cc0a284f2892349643ac448b8e6e0dfc3ac447b898e4a949dc9335017a1a3c01b8fee8657198c161426d945642e44f64005800a001c136832b137a22cc234c27f1349110e3dc87d1036a271a195c279000909b6002826d096209e44de827f134a24a42468197137e1fe446a809684db001413c89ce800b0014221826d14762784195875884db001c277826d22920d8c4f18a3f0616227c04388c11452065c22687f7099e21443f0945d0cfe1dfc8774443800a110c51d846913c1110e22189f508f6496451f447b89a209544949415258e1ee43e881b5145111a600388b30eb1110e00384ef04d90f9e434847b22aa17640b9426d8e6e05ba0eec4c72231001600281dd139a12c44f0889f010e065c3fc8efb23420f9ca0641dd800e001425884ef229209b44e88925137a1344185889f010e065c3fc9443123a3bec33f8307281a2634331859b03ba110c36c426d800a452400384b1069e09b44f28271134e178485687f50bee166c9b7426d869e452400384b1113e021c0cb87f91df609c4a068663012e) (ReplayFast.packedGroup 6 0xde600292bc86bb00144f8435b800a272a1aac00514690d3e0028a008697001450d4347800a2eba1a2c00514490cfe0028ab0866300144c14329800a277a18cc00513690c06002896685af00144ce4245800a28e20f6c00517c907ae0028a0e831b00145ca408983da07ac612404180824f4c04482e8808301041b08221026e1a349e981b9061a206444240ab818e0592044c60f27a500a61a98028808320ac0448221031a0b5c122804101550b5e2ed917f05ad06369e9882b03720884044801327963f4c9df88a9031a41cc2a5821485d308849ee8f1e85c31cec02385f884d3181402c826885bb152c83942af887620f2153c6e90dd607a2152c4850e4e0a7c2ca809906d63e0a148d395274e4afa13ed4170602279a13bc27704ea280a136c4c5116107ce39381f303ed0076261801c83ef0da477541f38f6244d20dbc467036e3aec1d68eac836f0ec490d41b5800a4fca0cec005140226d413889ca82eb3f440698242826b00144ef9407146d04c60fb89ce8147275450289fd0522279a026c4dd0951007639681ee800f28dc002d423000e07cc002909d2536028c002909d06ce0074026800713ca27844ed8353095a42b42fb80c704fe3d2c4d340f787b2409a051c01d009a2752015c36711120714792846305e9007600381f3003a0a9c002401d826a09f419b8305000e07cc2648137000a007426882e126ee1ed43dc85f71df61f440da80f70056028c0ba84e707b247640638395084e000c20b40a381ee013400381f3000a13bc051816c81ef0074268827d05c21ee43e881b50f66214409a800703e6001404384f701ee001c13640f78852289c4bf843114160f648ec80c7033a1c7200ec00701ee007409a8131000a001c0f9804d014504c6003898881474fc4051401d84fa0cdc1828007010e133c15784ad1116039c0da81b7003a1fe43fd866306321e7c3b3834d054a04b409880fd03d6268c51f800703e60014a2b82dd0ba2178c349878e85bb001c4fb42a7a536427213ec2dd140a001c0f9873704f9028e27383670dca132409b83d9072a47641cf840b0952028c089885d0cb20274227929d0aa642aa13ec27d06620a9c268800513ce27f419f81b4854f09f44bc89e70bde27f213ec27d000a0ba484e427d866217c44f3804d000e07cc00282a713fa06dc3318a0506de280c0d394571356178c2e8827d0d26264c0dc8329061a10ac0ad8432854f27f419884ad054e25e219fc7fb0ece4c4c19f4331800e281a194c30d00221c7489e42e9a7e2021a029c66300a50b5e11083610d1a181411083610d1a3cb40e289470b9e0912155d2ef13cd001684e82d709a20aac00289c108860b8216bc2ab000e2742155d423000e07cc84e82d70e6e0aac1ae84d1000a0ca4460886285af0aac1ae84d1213a001416b84ad10c6245c50142d7944e0b3e13c89fc8557427400282ab11160abe0038a2a836f039c0db42aba13a001415782ab000e25b41e48a06855f0abc00381f3213a001451f8a07010e0d3c33383950f721cdc50a87d10c8e28f2157d09d000a133c0038a0714560d3c25688628557001c25982aa853717ec1f940f7947e222c515400781ee42740029385000d03de07b9422836f12b4200844d05d103de84e925901ee427400393850eb103de84e925901ee42741678929036e133c513848d055e27b44e388cd0502266207bd09d01ee24a426782cf066e0a6c4608007060a00741a782d7139d0b3e167802b213a1d5c8a087588653281416ec88b13f90b5e1b586e724c608843c38230859f427404380f7140a06dc4fe42c1944e0ade13f89b0856b183c91342af860a0d3c48e42ab895a29d2151c89b16f20d545d642999f4a0a5a0a9c68902a5091e26a8246852312dc457425789724c5a12ac5230695094609c8742819f036c0674085810a094211cc36105b908c646c8080830f043c45d40318062061a10dcdbf021107764a893c712e907564a7838a8397072c11c8db68397145473941c783da07ac6c241b78b0210020d1c09d0701066604a89a8832f048485441919c1a0a8c7604183925e28820bcd0b90ede21820afc0590b61054e16b90b8827b1c9489940f3827a03ca07ac199142d035e21189fa809b013484e40c1a71e1bc205dc63504ad02d620c8266810b1efc4064053851a252c00082bc809b001c14d80f525360a6c07a81531e920a6c07a804d28460a341b3813908b61f041b8404d853603d4a11810d010e4564029830f02a6077406180b5010a1b4486e81d503060132042c15303ba014c1879423053603d40868087018602d48ac83670272021499880c1017609640bc40c38442078a042c0532846021414d80f5270604340439159061e054c0ee80c3113a02d403080c0816b133c93080b509e5030e0a98053053603d4a11810d010a4564264830f09de43240d1912503421b4c21a8486816b1fdc42881ca810b0a6c07a830f02a607741b386c9056e0ad493180b50109030648393028177242498040859db23b7473a82370c6207b45654053853603d42778053010a08849258f14810b014c0a981dd053603d42779423021a13248ac80850176167c2c78597090e0e4436b86a905221e248a982be8177014c14d80f52846456404283f510ce4e0ca1d81bb02a6043427786dd090e01d410c4085853603d40299423021a)) (q (ReplayFast.packedGroup 6 0x3d54063816310de047c089804707c650a43f882c9061e0c0c1bc411f90de3a3a002c57d05be01a40e7811f014606a407e8005031a27e416f811f02c60bdc0a9418d81fa06a416f80a3023e01a42be81cf031a2ecc1878b9904a62f120c6c00510520bdc164830f031a2a7c5d28bb109b2108a0c6c2f7031a0b4c3d38779271a25ea0c6c31305122a5c1088b8e800b0bdc065833f03da0d1c002938d0eee0c3c3d29129031905ee0b1895e82a728544f48a0b12be0d6411f411f8146047c0b68f8311c5047e16880ca81470b7c72f80a31e921adc73540a382a613744858de71cce20f41e9815305be028c14f91f50eaa3f7470f81a10da5028e16f8e5f02a601a48bf817b0452379c733883d07a609a4288857d1b9e0bdc08f811d02c61adc361830f052e07a41c393cb049601f418186c104fe028a0bdcde71cce20f41e9826905be397c2be80690aaa05ec08f811d217a03640e8804d11f109a641e82df1cbe399c15a87f10e5e155416f8e5f1b9e047485e929b25a64674134415385be06a417b808701fa09140a9835c88470cf424b43679e7e0794802426986ce182413443f5a20e432a1b2c6530b4a1a1c3704315869a0d3a175d3a31e5617a2108c4d9092d06d603e800702de0d3c95b866306ba1cac99e873d065206d41a280e7062a4b1a0e6c4d50779030639b87cb0181056e108821302b61d420c9c137051a0d9484a86a70f861d6c177857707ea16bc03481cd05d6064c15e4413854e42aa026c4c107b20132200c07d08022b3458844018b7616e456443f584b61d6a1f3c0cb02d90ef6065808686f3150470b431d8ad23ee218bd03321a90b0e75187071c3104361c585590779012e891804a81970d3c0658007021a0ca41ba8344819705bc23082c323b20d6c1a78279033a1cf406542c3821a0ca407e834501ce0d3c37a824506a60c14333934b0f6d053e13c835a821b04341a7807d029e09fc18c410da4b204320a7c10d24b20434934834f07c20d6a089c36723c20c72086c2c323b205bc9f8810d02260d3c1ae82ff06f20c040a7887d06320c5c1aac27f00f90c5e161816f069e04341a593f106ba0bfc1bc91d902260c040a7887d0632013c95c8006809f0ce40278372829f0d2c0a786f10956001c19e83730f6a3bec37c911f0b663c7c18c43018292478444a42c382de0d6c1a79309058619dc1388319073e21d2161c301000e0d1425b834f113e0d7417f87810cc60d6c138831905860be2180c34f06b60c5c180835525720f821aac0df06aa001a1f0c27900f90d561a284b7067a227c1ae85c70f6a3bec37c85b305fe1e0433187b70ece0e540f5870f04e20b5c8fc8318862f227c1ae834f05fe249411f834485f30d3c1ad827505ad0b2626e848112150aa67288d95024638720a5c10902964fdc6b140998e4e0262148c6530a390a1e69e8d3f0756350a119c46f258108be2ac880083df135c3e74115897e0d4c46e87450f6a198c77d82910db901f61aa807d130a07bc1aa81571476032c513844d0986446c39689e10466198c38240cb86aa01f44c2808701960b4451e40cb86aa021c0ab8a3b09861cb44498a2706aa01f44c2816312d2280c1a981571476446c4f086e3010e26dc3ac9431019604544f941fb86a64a8a0abc07d130a0d540ab81ef82c625a20abca0302ae1ed43b5931d144d055e501835502ae28f40e483e082af280c19e835306e617cc501833d06a60dcc17b807d130a0d54333830713c2267c0b1889f12d2021c26a81570cfe1c4442a885121b2123c4db4157851a0d8c7be856103821d640689295054d032e17c8289045d01f603e8a028137114407c407d813628ec03e8375144d026e501807d02a20d540b2813702ae021c39693150cde120451380cb0cc619d4073809b147a10bc4f9869f050e1ddc8de81ef03f602cc35e428782a205940ab808700fa280c1aa93150cc6289c073809b147a10bc4f9869f090219d43378137060a1e84154828703f71b940f7836121560cd40e2822127c250c20f7c3550e5a280c26189cd0eb209d40f7899f061a4ffa04dc15102ca0d540ab8087262a1cb4065866f140623d44e6809b2341055e50183cb00f9026e1aa872305921e7203ec9e114060d5488d8a3b01360a340e4830b00fa28f407e8101010e1a7c81d90df21c227345138157096e0c5c95f93ef0f66198c05891050a81026e4f983f506aa100451e872709024c2403d869701360c3c0fd83e68137100451e809b133d10061aa911b1476203c501409b94060d5404d827513990fd61aa911b1476280c19e808709ae040403e87cf13e501f6501830b07ea28f49c68ef70f661dd477d87db06aa446c18b8a3b010e23bc183899f144e05ac25b807c862f0a341aa911b1476417419e88ef12d20c1c087899f144e1d6425b831687eb07241aa41fb8dae15340fd40d186120a341b18139012e4a5c94a86710d26034492943e7861e1b6a1f1d4290fb10f76242844112150d0e26a834322290f6e06784a887af0c14073866a82430f6421b84dd0242109a1e7c51f26c90f3626090968793141c0cac1951c610dde26c874e825b1ed43db8efb0ece04b406f92630de20d2c3eb80068327064c1bb43c38b720c7a1dcc8fb231d0e6e34a88f70c5a18d477141df9cb6077c6ad4077840601da1c0c6e520061c22002c0051781) (ReplayFast.packedGroup 6 0x3c62608006819703c4065819481e7036483140978a0222fa01ec03d012d03c636f819481df51246c140eb836e0f4c02540d1885a012a065c125024e3502060c11d0115028e0258f7f0181025e421822f071d01c61a8870c80b701c4025402386fa012a003c05b02de032c09b830b00461b9c84a81e10af6064c034800701e203bc7f58fd105160672003c0cb02de016c1a2830b00464d540c98087000e12dc34c8137212a0d3c14691112686198c33881a9257e491c42280a30661008e1a7824506a6008c065805b068a05b444f8087012e198c33b8007096e0cf437b819d05f2212c3ee81aa812f0d3c12283530046032c02d80970339008e065805b06160a340b7813706c21f041b893930196016c185816f051a0af4000834501e6061c1b0943b010e120c08881c3089a03f419884090045028e08084d71dee1f84a048f1125520d6a02dc34f07ce021c02d87e90e9a0344075800680b7045c33f80d1000e0d74051834f067a0bfc3c9833124021c9403e827f063204b41a5805b0fad04b61ae816f069e0bfc0688007067a040c18a80a7025a0dca08bc35d0206028c1a28f1109ae0cc492c834f00fa09fc18c9269029d028e12280d1000e0d3c19e80a306ba1f3c19881170f66214485c83bc822f0344003834f01d7171c1ae40d186ba03441a7824501d61a240818343068903ae1de816c8147136405140d1822e05ba065c34f06520d14065807d06ea003400340cb869e0ca4182833702a209141a9837302da054412281cd069e0d4c09e87b30f6a214477d871301a204d42fb835b01964764063825101d622b20a8c16d02a2021c0ab87b51df61bd409a4157869e053c0b6816f027a0d3c1948305066e4d84140835d05ca0b5a0a8c329068a04f440b80fb000d04f61a78329066e0c141f380870f260cc409e824506a606741b987b70ece0d1407382ec827b05b40ce8319069e09fc306807c81a3444c89680a3839a0cc2025c9f90096028c799404b83d6012c0e489e901a2257c19d813d0902021c05e8a0a827b07ac0258a1122861802068c04b03d6131403e813d03e1028e0f5804b0f16059a025ca1502ae03440f589ad02a225ec0258a09035a257c13880a31385054606889ad02ae07ac0d3895f02ee28244378252814707ac4bd80d102a22d1c385815b13ae066c4f4810f0145056e0ab86b51415055e0a88a1282a70c2410f40d182a2284c0688375141503464eb815700fa07ac068818d034e227c38589e905fe054a068c9d703d6021c26a815b12f605ec09c81511426000c43f804f13d23c3406889c304ea26520adc70b014607aa0a8c1eb02a207ac00685831e39055e140899502ae062c4af815b03d63ccc437897a82b706d40e887690f66211413f869d142626b417b91f3261639bc04882a102b5074605881ea836b07ac13f85831359062e0ab81eb086e02dc783415782ae062a0d3c16303d5062e31083531426282419e865d109e3ccc78e874d00820dcc17f89e882b7062c4eb415782a207aa027c2ff06a60cf4162823f005e1d140fd836526ed012e1a9804b009d05460a8816312f60d4c0ad8337060a0dcc3d98ef7001a4814043839f003a3c720a8c95f06a6056c2668305047e2f82051c151142a0d7c043920502021de442c81b505ee0bfc18389e9034e028c94f920b0bee19fc0ab89950e62166c0d885070db506d61af92051dee1ecc47781a79426056e88d89d6817b040c17f93ae80970bdc88f8271051e21144f493ab138500ae2498498801b1bb4310800d036a446c0e8872b017a0c442cd802b0095030614380c11c060ec470340c1875e0eb470740bd817a1bb4310800d03d902f63768621001a06d40e881b104521bb4310800d036a43f488d804b090a01fc05e81630182069c0ad806580ca070613e899282b70204181815a834f1bb4310800d036a012c261872b234903063768621001a06d424281d10e560e2ca149323100102f602581d10e56059495b86c50c9d02864b78999131e0f5c4c9404b8dda188400683ef0369003606084c30e560a14006872b03a20304417858d0057141c327400d82ca030426182110e5613840068643234d003610885df017a0c3413780bd061a030410885dd0bbe058c00680a10102175c2e5869303a21cac32784032322012c01585070da500ae09c82110bae172c34981d10dca19bc33d8239044e00aa05ec0c10422177c0b180a10bae172c349872b0db61b5424284810cde19ec0d381c10179094e13889c2834f021c36a8663010201fc1818d45034e257c4eb85311415069e038825282b700346d28d3b1bfa37dc1d791b0818305bc10885df01820c6416b827b069d030605082110bbe030441781a7061a07040ad425392a62664298898e84233b94108816e84531cac952421183a21cac8f841d183a205bc2ba882e83a3130c39581d10e0907b621f81b483a319bc33a887a835316bc45b418d89021f5209ec50702ce137c09e829d11ad059e8ed80a91385028e4bd8087000618841e58f1d1e662be44eb400581460e54002411f8b52102a089c6351dcd01461a9804e800b0b7c6f380a31cce00140db84790226032c7fb91bf00a20e3406580f70992059a028c05119fd044e6f38e67000a028c23c81b705be044c7fb91bf071a000c02641139bce399c00280a3036e0b7c034857d039e)))) (q (q (q (ReplayFast.packedGroup 6 0xe9c83c88fb1ff23c7a060c00702c60a84240811d00ea142406086d120f20aa40ce89028183001c24080c0848301941294213800e12141518047014e0bf2074c509000d0376284808a80eb001c03a80dd090a01fa06ec00700ea121443c8ff280eb0a84074806510f23fcc00382a101d2019438c887905ee02fc01280750b3e007c10980dd031e498c405418f800e000409b80d5009a202a06ec007031e000426284dd0442058c09b8395072e0474132832101ba3fe406a8f1f1ebe238206ec007260e03741208453056908ae1ca807883cf42bc405921481d303a40f388790c2d03a60038221054208ac0f38879017e00940b184c5026e047403083bb04ca01e400f8327072e0acc133906308a6035415a8087030203a215ac815129903a608380e91c6e392c22c8dde81d3021c074897e8567001c43c885b1f1e058c08e80870c1e0604724818100fa18d4720422b86d24eca0f3c007098a01849a9419d8c6a01f205ac41b01690636285818c804b06741158024833b06740034025800e0dbc00e802503ce120404384c502aa15bc0b18e7f04320282152c507000d079e2b781e701d50346068801a8547001c242890c85430d841108265a39a099211cc00704721b4a14ec54b11490a460038485074d0a3e458800683b714bc0ed8c24851b001c262813707ee115a145cf5f000d07d60b88547052243ca056c76d03ea02b2138c33d06a60dcc9bb87b509123a1212cd0cf116a03aa0fbcf7f001640620e5c43d0b89072622688ec81a3034403e419b83962b6445c418d9b1e143c0258ed880e3096460f401b93f607bc4be800700e228840e4801b13d501c603889d901e6287c19e800703de25f41a8819b13d60a3418581f71dee214481e920522560d8404389c5031a17ec03e41f780e227640798a1f03de25f419e819b13d6285c25b830b051a1ecc42288ef0dee0c1c331899702d64414a2240718516287c006807d03de25f400389fb066e0a740fb8a2109b209e41e58497138a021c164841b00e107de0f7897d13f60a2c50f829d000e072402a89eb010e09c416a89c50cfe07da145c9fb06ea285a0f7c28b13d607bc0738a2083df001c0f7829d13f60d4c147429d93f60c1407989d883df001c4fd828b13d6058c4b08a1f058e27640f78307132e054c4d7827f00fa3f64a0741ef86a607ba147c16303de2582145c00713f6058c4b082ff069a07be11f8a168037006c50f833d00aa07bc043401b800e006c1b489c504e3001c13889af21fa0f82073c1c9000d01c607f89eb01fa0f2c04383050b1228849bb81fb072a17dc33f8a17276a039c4cb805b00e10a264cb80231331062e402818a850f048c6d941998332256a04ac98b012a254a141ca1f12d602544dc427d887e001a03dc60b00f6015415286b90c0109ee008804084ef1a4c17a41c1a82e070213ac163000d05ee0bd828100f900d669c80351ad1054620b82ac806b35cc6cd8d9d1b0235740a88035084109b620c8ede843b112410e4269805e0fc43e3426182de36642848d8c84b738540918e4884b333ac0b38cfc84ab3aac6c4804b1d95094e12a825302de05b46b842559d2635b40258e9c84a735ac0b38e9684a335cc74c816f1d3d0916721816f1c7108e628580ea83ef1c8c0fb423782da012c6c3422f907a085a114ceaf00963b52113c16f1d5d051e07282232716051a10fc33b0672255210ecebd214e3912108ced902ce3b120f6ceb31d8a05bc6c741eb900a229c0c541138c66044a09ac48508890046186882b026a06e400893c105ce163c2ea41e19a8e1b446a641d1816e05920e6c4070c8203aa0dad075036906fe39381f681d327b451580e913b505260a48fc6836f018481a41b5907a0bc20d6c0eb008e032a0d5cd330e7634c20d4d0c920fe30447a241a7834e0afa0c5c6dd0db6062c32741a7a66e49b20cec72d04d906562ba82ac83271374003418b8caa111a0c3c4d702021f84232417b932609dc4e0417786460fd2025c3af009505be1d6804a82db0eac02541678762012a0adc56706cd055e74783e282a3015c18e414f8c720b7209ecb6d054504d6296825481e7446c003408d854e196a03dc72911bd01561f384e50e4e120402a84c50a1a106403d405587ce0b440b24049846e150c12782830f321e5c40e87bb056500ce02a80490aba001c0199209072500ce00383fd011a202c07980330a264c3a019c55d000e13740248fdd07fa0edc1da850d006618ec3af40f3800e13742ae80491fba46fc1fe83b7006607f47d8852d0b5a1d4c06a80d90195023602a8001009215740468393237e01b420381bf000e007c26e82d908a605cc904408d800e1574024839309ba15740248001237e0ff42e6803300aa06e4046825f04b601b40798395110a0134229933f111e0592079c001246e4e0c10e8f56811b0ed4046405580aa15740248001237e09840798259101643c42be81e910da04b62298117809a001a079c05504ba202c0008049237e15742be840520c621b422980db215501561fe8395000201248df855d0b9a00cc1fe81fd101601540799063076e3ec403681170032420422a86570db1045e00f80d5019503ce1da8405084a023202ac80b000201248df83fd076a173402a842501e61014046c64b073601f202ac049237e397c000806d003e023402a4111a0de) (ReplayFast.packedGroup 6 0x34c2aa80eb00c20e9c12f85570a6a033c00180d100fe01e4819903f021200c46de81d30042041c290822d1f561df43c1876108fa05c46758ea71c8238340c8847708b2062406680ed1baa024c004403d825e02fc06980e9007a03bea1480ea807b03440698061019e000c01e8fff0c2e40cc01d81070a4203bc23b883522f103be2f5907311d100f605f80d301d2018407785eb007a01fc03c803183a6097c01d8039006103be03085270b52169c1d3922520d201fc81f83bb0076074c12f803182123b0c7068ea70ca6116401840bf817e033c06980e9000615bc2a586410d7e463c35981d3020e1b342f5814f0b4616a4a14835701de0834103922520d2034401081091d3603447618ec11d0615ac0fa40ef86ae09748bf84a908f20344077426580463a9a131c27912e5057e13389c6822307a4302815e813f4324405809f022109860688fe700f9097e7608ed702da3ac212ece9b1d2a05bc6b7415b8a8a056a12cc62d00f9001e1e6800684930984003407b80f6001a0d4c1a9000d025e04b8006807b00f400342439046001a120cf45000d00ae015800684630f24003422b87ba001a04cc099000d048609080068427242c003420b85c2001a100c285000d07fe1f2800683fb143c00341f38bda001a054c0a9000d07c62fc800683cf1fac00341d78aca001a0e7c86f000d071622280068387100c00341bf83e2001a0d8c1b1000d06f60eb800683770a7c0034185830a001a058c0b1000d06e627f8006835b4c1c003418da62a001a0bcd209000d05d68fa800682c74704003414d89b6001a0a2c481000d04d62428006825f1cc4003411f89c2001a089c437000d041e3968006820b1c9c00340dd8a1a001a069c50b000d033e28280068197140c00340c18a02001a05fc4fd000d0236262800680ef130c0034075831a001a031c113120a3b2a02fc00709ba22144238298806f001c834803707763d7a026c00709ba04d42608639028a43948e040458556281a00ec007026e0884012801d009a011498380d300c60d8434681c50526104c19a84a11fae0b6c736806900be1fb2034c007090a000a031c57d039d0116003801d02c608847fc8243008a23f202fc54b0aa61b62026c7cb000e009402f8069003a070c1888163260e037405f401d803a1c64003401d800e00940de81b9098a04dc0268075003a018c35481a10a5a13740464063800e131409b86e709be0f6c0a6401d800e058c01281b900ea047402681bd003a06ec03180a701a601dc40a81f31ff242ca05fcff9019501de00385a9015206842f54063800e129424f8025037a007411088351e3e233c10081ff0b5217ac03183f9051a03aa03ac007009a00940de801d037621e41108691018202fc03a8f1f119e17548064075804a013403b80c1014e082c03a40c18376000441a832d08fa244a05fc00709b6131409b84a90816026c069930680ef06ec43c822a809b001c01281bd003a06ec0dc887902c6131409b804d09b6120406080bf00ee081c0ff86d9242a05d42a98451054e2382060c00709b6131409b926312023d4c04d849b095102fe003804d0902136c01281bb10f20884262813700ea02fc00f845108fe105c1938f4e811f10ec0034075800e120401280751de600cc0f3883480eb001c24084db098a00940de801d037621e4110890d000603ac73d8597242a05d408f85ea809b001c01280750099018e1519262809b001c0478063004a06e40df81bd0376030402680cf0b3e3dfa067c0070a161eb2060c007011e018c0df8025037a00740dc84c5026e081c0ff86d90f5a20d490a8553014e17ac15385a909fa12a2026c00702c606e408e81bd0376088409b8105054e013406580c101d63bcc7bf40c1921a475c351408f804a21e403b81fd040a20d4053808f0182079c07540c1855e001a047c075000d018e0038163004a06e408e81bd003a06ec43c8221026e127c25080cf066a097c12e808f01aa114c983926303ce018c03b81fd040a4854083823900eb121441e406380c6032c42d90a880c7001c242850900f2022a012c0c100ea0884012812f00c605e447f81ad0432165c13382630d7e1acc190886b110906b600380c100ea00940bc88ff0e62142c931812f054201941ca80d11d3505e600382a102c6232c01280c100ea084c9728007004a01d4060812f09b611fc35982190442058c7fc850b02f203ac0d682590491084e110823080c7001c0978025018201d4150822102c6018c1098241046303541184241800e131409b906284271e440974063800e131409b80cb00c611443cd420b800e131409b826a82f3001c06091f5000e058c7fc850b000e04bc2628f5f187a0e5482f412f800e058c150811d010e00940608075026e032c097817904164bbc41b835f1dee1ecc4f3866713a5082e0bc818f93ca0f2c503417992ee26244bc817912e904be00381bf07a20532012c0c100ea009405a8007098a04bc07586cd208d04be003926303ce4c1a012c00705420c4443c80c100ea08840b180251ff2090c467820b01d602fc82f8399031e007a012c007018200940b18ff9042610dc09742138faa001a097c2e9025d03060038507000e01d41508221090a03043e582130546099436586cf12460902151c0070442084c0538f5e84cb001c06087cb02c6120424280251efe)) (q (ReplayFast.packedGroup 6 0x18405c402d81e2015c16c910f0142003c0058232804f0004013807702a9009e013802d00021b3c1528145026a013488780350da20952016c135028a009c026910f006a000436886cf00ca05bc016406580ca04d40a28027006a000436886cf1b29019609a8145004e0134887803500021b44367806382da00b201ac2f3006a23ea026c135028a0a94007800b25820e9c787851f0a4e0f3c47d8179239603c47df820b27ca059407881350272146a025c44d01ca050425c83c6807b048c707804b1c0500de0b78064805b36040b38eb4804f0a9400086cf0da2018c03e401392da1a244ad4001854a004c0628135028a000436286cb0092009c01688912442187c0e78164805b000400980c50092152c0a28135004e15b415385a7009a0a2c35c86c50b3a472c2ea80a722fe0a5c0b2811710d21d8c0e78196804f0f640c983568003004c0628135028a00b4129883d000200c409280cd024e057c8bf828b022e403c06a92c08003461c7b0802708da085c0008116806b0184787803702f100b603081352066031400980f11f7d004e06082a5005a004c01a813502b203140a78253024e03440c64035826a0564016806101d2034481f88aa805b004c0ac8135028a20f4097800d005a09d401a82f10daa04a40ac814f028a021c08180c5026a094c093812502be06e480b808105720c1c01e8990806b05640a780c5026a05147ff85790522094c80b8127024a057a016c621002601a40ac814f026a051441e80c5006a1abc7ff85790326094c1d38127024a0054033802d210245fc254841f02be403c03d8d751ac6056c6c2407b82b2053c0928127026a051441e80c500f635e46be81ab1a6e35840f281b280f704bc09a806582da365201ac83d05e2069a009c159029e04d40a2883d018a1b1435c86cb1f1e22f42b78f7f0326004c1ab90a907be00d40f4926d0f96022a01ac55104a207640938034802704d40a28f7f002a064c41e81590d720bc4034814f083e06d419284a908aa004c0d3876323b24042009c321026a05147bf800b107a056435c82f11f1e1b142cd807b0c1e0db413a901701c2004c03293ad02ee02b404a41b5826a051441e81590d720bc445e814f2142069e0c08086819b094c0668127183505660ac8135054a0f040138145107a08620c6c0e91b11053e09a8145036a07047c78f7f018206340a781371812405c0b782310a7506361528c8302de302a0a7c1c1054a04d40a2883d0d720bc47c781b5029e14ec0b780d1034e07820a7c14503821b2c09a8193054a3dfc00a856f117a3e3c35c86c5036a063480787cb029e115425483df03d2164c0688e46829f49b4854814f000e006c1f483f11b61070615281b5026a03a4723816d1ca106d609a8145107a03147168e27038238e40ed907500c206d471e8f0f059638ec1528e350c5238fc09789f283b70a9401841c18d9638fa0dcc8c517522e9c5d58a5f089a12d4473418d81e6063404041a78b360702062d17f028a04d43e980c50016443c0d2c00300ad03160a281350fa603c41d38f0f0a52147c0bc80c50a35057e29d8d3d02da350a0acc135028a04a603f80611f1e20f449140e1a726069a051c99312a607244cc40a187f250a2013c02708e60ab40ca87d30a3e05e41c8800f2099009e7ca8473032a009c050815902f10286239819501420344097864e814311cc01380a104ea021c02d899913260a240e48952814303a424e40279ec211b423982ad0a3e20f48c38195004e2bac3678c23034a021c05180a0819b0334612816d183103360b380cc8147052c051811703b60384066c16f19b1028e32780d0804f094c7b0846d08e60ab428f8e69230e01ac0ca80e902363fac36a80a3004e045c0b28129035a516c32680d11b1100c601882450096059c71a4095931e254c00d80950c7902e6787864e810701842f38f0e800f020c06980068107001c1528edc800f001c06680e91b32001c066816f01d23b42024c0f10226425a003d17f009202e4041811302c6001c021815f203a3b520afc113000e0f64078846f00ad020e02480830173343466d854f1149020e024808302be1f4c8bf8415037202e20afc08301a63ae2041c08302be3aa411380e91d71057e3e9808300920e7c05c90a70e763e3470d81231c9d02e67c68ed4810701246bd8d910a9e0e2c2a7945302c501260248d8d01d23662024c167009202e40af87d322fe020a0afc16722fe11ac0af82a519e2045a0afc73b0716147c152821c8173059c75e80d31db9020e1528cf100af058c08b80430722148c28f88ea8093059c2bf8229054a3aa2010c07f03a60eec0308079206600ec0108207051601246e58df11c0636a40848083049e015c05c8fe08093034431081f51b4e367c6d18da10092093c00d8daf004618e40af41f58c42006c1f683eb1c1237bc6f28dc90c72015c11a90511c1500866f58e0f1b9a381c0108dac83230a2c00482010a410626366817482e3087c9bb402f86a600ba077c2d9001100862a48235004101261f4804881db3b64759816d1d8903361248ebc817f363c76c804b1d65024e0c980dc807b051409a86c90d8a40fc11740319a9635240b68d4e805b364c11b8d7e801300b403080090dfa04bc8a585210d86246c03c402d81a602fc07480ee80430fac0164009825e00f428f80e9017e) (ReplayFast.packedGroup 6 0xfc1088d8e807f00fc0a680dd01e23e3201fc17503ed00ce01980bf08e2011c05f827d1db201f479c80070c4609b2019cd8f00b6044c009402f80023932016c7df04ad007e07881e90baa4e7a00cc02f003e002c1cc8391005e007c033817903a601340c9803f00160e640168037074600cc1d080190aba303402b40378aaa05ca016c5230721007e0e98193005e00fc0168387072e00cc089917f022e007c22981e9076e0064026805107b2018c442858b0352396200fc113032600bc0e9803f005a006402680510712007c02c8407013e00dc03e4059832600bc0e9803f005a0e2400f8019009a39fc8f0805908223f440f1816480c7074c0bd405983a609ba028c02f03a6064c01f800d005900fe01f8806805b000c01783d9032603c48bf805108de00b2028c01903a600bc6b2804d80c241ea017c11301e2074c7df81b7005e013408980e901d500be0e9802f0092013400c856f0c82018c8c783c5015900de0a588110c6a077a00cd17f0afa01a400c8033854e0e1c001401980d2074c87090410afa0f6408b8065070e0e2400c803708a605a200cc1d321c201442be8d9723b2006406181648033074c0328395010e438408980330afa0144031806d00d241ec0138389070e3f947358d9723b2045c82090e106c215f4036816503460064229805924ca50b40c7810104b24a7a032c06503a601b4034907b00a2018c019805b035d01960e9806d00d241ec028806307b203c41db806508de20f2034c1d301e2044c036805100c63efc000903501d50196044819f03f214aa031c6d1031101460e980f100a2018c4038001037d018e0e98051022603c40248fbf053a45fc08b80010a96431c82090e106c201b4089819301e203740e686b3002a018c04e8165015605e41c1859d23961042031c0d901b60bba028c1d3006601b408980f10a6e41ec81a8fbe806700cc017403f8002071201ac87109aa0d4c3768279137a09d44ac827f009e269c4e9827b131e0c1c4128185003500be0248c110515009e0e38108804b035499b8fc7007e0a2a00bc061207d004e13e801300ee041c38080170ade168200bc58f00ee041c372806f0002005c684815125c9005e08380770d8d004e037827d003601f40098597004e00248398521002e00d45028a3f005e0d4c13c8205061e273c01289e3099a25aa017c27d00de009c00480170b2e41cc29085eb044a000447f841b005e407c7a690f925c9005e00d84bb04fa01bc013859720e600242d9858f006a0144102830f061a106c05a8017027a270418d89bc80a309f4290917f0bd6089400482a7000223fc9728e6902a21b5c04682b11e2a452a01ac00100aa039c05781e7023a1aec972402f800209f403e89cf005e28fc2fd8ede805f2814000805501ce02bc043811d030227d417f8e30804f09f403e801b000e16e4502854102fa009c0548130804f09f403e801b000e16e42a08a3f13c6006c13e8a0506a613344b5801d0261004e00d827d00fa26841dc85b9000d003692d8013004e04fc0b28363001a07cc0de82e300a100360978001087a004c2cc802f001a0c2c0c5400d805e1664000843d0026009c09f8165023e071409780dd001a00ac8b6808706c6156c33e82f7061a14b414a803521c209dc07e806300de03ac1bd880b027e39640514063804e04fc006830300c604ac3c28a0480c727f45148a2b058e276a028c11f02c210940e1402f825e154c0e54027825e000421e802700a22572013c599001a04bc000843d004e072c0e185b30bee00bc4b5896304e21ad417b81eb12b1009e000802712d900be0008027811a06fa009c395004e00340978001087a021c00980510326037425589e7140e28144ae89fd0692051a009c08700ca068433f843d0b32004c034812f04ea1c84006802f0396070c2d985f704e2018c4c44069825e000417b818a802700340438065004e1664097800100260bdc2bc87ac80cb009c2cc800d025e000436d82f700ca09d404380290027004c4fb896d0d361cfc515402993ce257450289fd06921cfa009c01312d627d4514833b0e7d004e26a833d0052004c0fd4065825e000421e81931f060372031c2091455009e013812f000210f4028c08d012500be51f89f525de261a013c00d004e25ac50289f514520cec05e823c804f01440b2812f087a00340138a0712da27dc515869b017a0ecc04389e52612072c0e1833302e5009e0978001087a047c06e84ab038a018c013895b12c64d1411e402786a600bc4f680e5047e49fc17b8026805f0b1c1a9801b012204bc000843d05fe1e0411f82cd022a00bc134866313b6037c2d983ed037a4914755880b0d61018e4f3895d13fa0d2498d87690fc2088c11e4051801a018c0b281ef0506060c0cc803d06b20bfc0288955047e26c2031c12f009b00040ba403d8b0e257201bc673022100d6046860f0156206a018cdab050e34d2013c66303e500561098001854a000436786d1004e193c09a80010da20a9406281450d9e009c01a803700c6051409a82a500021b443678027006a362406280010da20a940a281350d9e009c01a8195006200dc04381031e1e002c00a8167007900de06280010da21b3c75a8027028a000436882a5026a1b3c01a803700021b4415286cf1d9500f615280010da204d402d803d01f20c3c1858990806b))) (q (q (ReplayFast.packedGroup 6 0x6403e833b04f200844328999131a26841ba804f047e00b4110803513220bdc0294021810e010c2d98011139e0ea44e34011839e031c8ec80110eaa0082021c04902c60dec0218091008e073c0638020808f012c4e3403f8326044c00a40338326044c043804712fe00540068003006625c41a9807d130e0cf413c897300a20dcc17f8977007e03240ee4051801a01f4001827912e61ecc3da885103ae42e401f89508043064c089902f0c3618541ec80f107320e748bf802100be17541c38048808f0594006800300fa02c413f8845010e011c028837f006e16cc09080b321d617ec4e386fb139d0146006807d05362692023c00d010e000c03e827f25de006401f898b135226c41eb816b134d00fe09b8019014e00741a0817f132100f617f931d007e003403e8281058209ec4cc403b84ea258a019c00d06a9009608981d0800700040ba800d020e2814001808700a2281c03e8025138217ec96a803310aa25e43b58275008e2572012c00d004a041c502807d007604e413a895d13fa1914072817f063e16ec4d5403b804a041c0288a0712f200640588993108a05ac3f340338006021c02883f3140d000e1ca8113032600948bf800313fa00644c9803b00a2281c00a80050d3e281425b803d00ae27040198275113e1912019c00d00a2281c03e897902ca050c0194057a7e244f438d8978807b0034012801913260144503807d0bf600f44e0405181ce00960128a07009b00040828174806702dc4d54025a2fe064c00683d9009a000c0788051010e102c08989e70e1601f40128979006603fc94f81190bee27040b2922522b221b2012c04d000627f408b80191326044c13a81cf12ba00944e080e5001a064c4ae807d002a2814322827324fe0cac4d54051809a000c4f3870b008a25e409c81170896091a026c19313ce044c026897904ea0e544ae8087217221540eb8015140901363858395008a021a023d21313f900fe4ad89ed242627d201ec479227900ee07880f6806f044c965402182760082018c08d27c900be00086dc8027004c1af8351140d004e4bc835313110036000812f001a001400980171cd21b6a013c03d0035004e2cd8012803f00140008f8d07f61b72009c00d025e01fc017400f81521d62005c2cf138d0016002801f0026002c013830d000201d442d800f00624b8400b403181a6002a015c10700121504003401f804e01fc00f800a804f001400581130fa5007e009800100e9002e000802701e2004c00f807101d60014015840707f2064c41381f1001e002c960402b800a009c00f8013000203ac03881a4804f0004009801f01d600143e9401f800a004c00083bb00c20bcc819807f1e1e064c14581b1002a23ec1304005802600040a6801f061e0c340138015000a00c41dd945f00c201e48198241006e00ac097800901a20c5c10d86c0806f45fc4138001019e03b2018c005004e007c187814d0026000407580710062011c04d8827011a0202018c0310002009c0098071000a053401b80f124c603740b286b707fe000c254844f007303c41cf83a108221754052840e806f00040ab80ea80630004013801301d6007c186830f00623a3ca148007006e0344097803e806f00040758f57029a00540848dbd04761b02018c001004e004c03880eb000a053400f830f01e2000c20584a91ef611e4a278031048618cc03e403181e20004013801300e205340028003095211e4227801f061e03ac2058f7b04863d5c0038407006e1d64018944f0072093403e80bb1ced00e612d8d8a800b05340138015003e0c3418780130002127c24a84a7094a037435b86c3123e001401c8239007603bc003403b894a129c24f81170002053424a80dd025e00542a0403980d60eeca2f807920663fdc13a8191081a066a002c14d093e0004013849501ba12942538005022e0022002c14d093e0004013849501ba247c03580050d861adc00f801300720c5c03c4039800208e401c8f6b042900e625284a7093e045a013c0d3004e39a400b403393aa25e4503837713f9009e01380130002034c369811307f6000405f40278026000406986d3003e044c13e830f28be0efc10180b522fe032c013914b0dca105c00b402784961d6200fc03301a600cc0978013004e00640a6800101e201fc03880eb000601541d08117073e1144227847907fa00e400f803720d602740218165072247647f4401f87b203c40758427007630f400f944f006201f44c582351ced00ee021815c80730524105402780fe00cc0978009020e004c003800101d63dac068802702ae1002019c013000205d403f80bf021a005a017c00104fa00fa009d0390d9a00bc0008175002600fa017d0390d9a00046c7401380b6004a010c6e90259005e0108017006600bca2f82a5083201848198ed91b8a39d46e38f6310263b7c2b1862b0a7900be00b8033005e00e442d402f802e0a941614021802e0a94019807f041e0b0c019803910b6005e0198017006601fc01d820f009a00bc161807f041e15fc00180611f1e40cc8bf828b012e008400d8125021500ee019807f009a000c0308079207e40cc01d80ed0182014467c88ab0106080c0424051809a00cc07680c1000601440b68ce50106193c0ce4051809a00cc07680c1000634540418ee90c9e0962026c3bb00670004019803f83da) (ReplayFast.packedGroup 5 0xbac4ea4011801627f44ae8a0500aa021c07389e7002225e426b85168023002c0738055010e04141b5920101320e1433c802f05ee00a2007c00d001d002e0c980030016041c07980150022006c4ed802114560d4c33384cd0f66258c77b827512fe4e3404780fd002d0086006801100fa0adc07d800a8023002c03b80030036000408381bb03aa008c759400b805a416c006801100420cf403e800300361f5c4228ef7109e1d34016800d00fa25fc4b183511676199c96380870016276c08789ec805b004401d800d00fa000c00d80210fae213c3a6884d0e96004409f841d274a00b44f680f50502054c4cc402d801a01f4001801b00421f5c427874d04fe10741408279134e274c4c78041137900865148011801a01f4001801b00424c743b8884f0fae1dac3da827f083a0a0400889b880430084006807d0006006c4b587d7109e1d3428c828104fe4b1c13c895312aa256c0208956804300cc13a802d0062003403e800300361f5c427874d067a09fc963828112e200841314031801a01f4001801b0fae211477b8b3b047a00aa016c275005a04dc4c3802b047a003403e83d7268a040413f89e313ea04644dc817f139d00ae00680010006006c0688023005607f4132402b801a000c00f873b00e60e34018802a806700cc046800101ce0154082827513ea021c08e82ff020638c414780048067039c006807d0006006c3eb884f0e9a171c13c80a9137d00b60068003003601f451f87d7109e1d34140827f04f2268c4dd89d100820e92012cf0d00390086001896f008225da00cc02303fa07fc7534011826227d402089a080070134010800300220592001c00d004a0084001801900fa09fc001835312e2269c058845e80230094008800d0eb2064c1ec813701e200b40d6888708e900b61d08300804b00441ca80250043064c00880f102720f640898395039e209c2278451007200343ac40198042000c00c801104ea28ac4b6931d0a4a1dac44f87b5083a27da010c1930032000400180f30456001413a89e501020c0c1828dfa803300b4515816506fe28fc00680a7000601f41ba89e50032268c1a0827913a100460018087002228ac2268021131200b4019896d06fe00dc51f85b3030e211437d4033802228ac043802120b500b6006800300fa09fc4dd40218326044c001827512da07241bd828b009202442d991ed002a28fa008c00d032600040ba8113010e000c03e835309aa00cc13a801104f20084063902f0bee1c4c0b888550ed609fc4aa810700790086006846900f90046006803304ea0064001807d007e00844a9801104f2255a010c00d0272021c26a800306a6)) (q (ReplayFast.packedGroup 4 0x1f477d88e5140a1b9425483d50e6a11344fe400f801a45fc0018007010e0004002870b0016006c03e89790026059402292050202041c3ba81191df6270431f817f00390026004800d000e021c002800b00fa003c4228ef710a220dc96a897923b22702007c00d09461284003808700020014385800b0006006c03e800f12ba09d44bc80450202041c08c863f004a2702007c00d0002002c001801b001e01f2004c193001a128c250849f000a001c00080d3019e1c2c0058003003601f406c904d02364cfc13a895d097a00243b58efb21a2035c47289d5140a0e0478681968013001c002808709aa112c07e87e2800f0e54006800b000e27f4001800101a603a400d80d100321cec0398479289d001e1ca800d0006006c03e800b0002041c50285b90022034c0748009000e0174039903315b100460c9800d22fe000c00080d301d2033c03e839508fe034400488270d66107c7f3400f91ca041c5024001801627f4000895d011a0a3c0154001801a000c00d800b13fa01f409f80e50786281403b80f3051e000c000801b0046020400f8e04800b002c001801b0002281c0738055020a279c043800f002a00440468275023a0aec0dd80051c620bec4ea832f13fa008c71b401581f6003a008c00d00162574001801b00fa28142dc89fd0022) (q (ReplayFast.packedGroup 1 0x42e44e089e7020e28142dc83c323da038c013817f13a9002600681930006006c005800f04ea257425e813322fe00240028007010e135400080cf0dc6) (ReplayFast.packedGroup 0 0x340038087000200140058003003601f48bf800f04ea2574004885525aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29897 : (runProg 6 (evenMask 217) (s29897,get4 s29897 0) p29897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h64 h72 h76 h80 h94 h96 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,(R (R (R Z4854 u8 8) u72 72) u96 96),Z1019,Z1019⟩,⟨Z1963,(R Z5926 u44 44),Z1963,Z1963⟩,⟨(R Z2810 u39 39),(R Z7247 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4010 u8 8) u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1219 24),Z5208,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u124 Z2274 124),Z6256,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3011,(R Z7587 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z519 12),Z4463,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1421 12),Z5373,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u80 Z2474 80),(R Z6636 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3205⟩,⟨⟨Z894,(R (R Z4778 u8 8) u72 72),Z894,Z894⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨(R Z2649 u60 60),(R Z6847 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨(R u93 Z1070 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6004 u44 44),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2840,Z7290,Z2840,Z2840⟩⟩,⟨⟨Z290,Z4123,Z290,Z290⟩,⟨Z1323,Z5249,Z1323,Z1323⟩,⟨(R u109 Z2323 109),Z6384,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,(R Z7714 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R Z563 u76 76),(R Z4547 u96 96),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),Z5433,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R Z6688 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3292⟩,⟨⟨Z931,(R (R Z4797 u8 8) u72 72),Z931,Z931⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5623,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2677,Z6903,Z2677,Z2677⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R Z5062 u96 96),Z1140,Z1140⟩,⟨Z2067,Z6084,Z2067,Z2067⟩,⟨Z2877,(R Z7370 u44 44),Z2877,Z2877⟩⟩,⟨⟨Z343,Z4207,Z343,Z343⟩,⟨(R Z1358 u94 94),Z5313,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2357 109),Z6496,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3090 124),(R Z7800 u44 44),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4687,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5463 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),(R Z6757 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3327⟩,⟨⟨Z971,(R (R (R Z4815 u8 8) u72 72) u96 96),Z971,Z971⟩,⟨(R u99 Z1852 99),Z5701,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2752,(R Z7015 u64 64),Z2752,Z2752⟩,Z3633⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z3982 u8 8) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1193,Z5129,Z1193,Z1193⟩,⟨Z2189,Z6172,Z2189,Z2189⟩,⟨Z2942,Z7516,Z2942,Z2942⟩⟩,⟨⟨Z465,Z4306,Z465,Z465⟩,⟨Z1395,Z5339,Z1395,Z1395⟩,⟨(R u109 Z2412 109),Z6564,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7832 u44 44) u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z776,(R (R Z4759 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1590 93),(R Z5521 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z6808,Z2575,Z2575⟩,Z3417⟩,⟨⟨(R u24 Z996 24),(R (R Z4834 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5754 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,Z7185,Z2776,Z2776⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,(R (R Z4859 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1971,Z5966,Z1971,Z1971⟩,⟨Z2820,Z7252,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z5218,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2297 45),Z6276,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,(R Z7612 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z538,(R Z4471 u96 96),Z538,Z538⟩,⟨Z1441,Z5380,Z1441,Z1441⟩,⟨(R u80 Z2480 80),(R (R Z6650 u44 44) u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R Z3209 u94 94)⟩,⟨⟨Z908,(R (R Z4783 u8 8) u72 72),Z908,Z908⟩,⟨Z1751,Z5588,Z1751,Z1751⟩,⟨(R Z2653 u60 60),(R Z6862 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4887 u8 8) u72 72) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2030,Z6016,Z2030,Z2030⟩,⟨Z2846,Z7330,Z2846,Z2846⟩⟩,⟨⟨(R Z294 u72 72),Z4142,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1330,(R Z5259 u96 96),Z1330,Z1330⟩,⟨(R u109 Z2328 109),(R Z6400 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3051,Z7743,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z579 12),(R Z4595 u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1493 93),Z5438,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),Z6704,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3298⟩,⟨⟨Z936,(R (R Z4801 u8 8) u72 72),Z936,Z936⟩,⟨Z1818,(R (R Z5656 u96 96) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z6909,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1146 u94 94),(R Z5077 u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2082 u72 72),Z6108,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2887,(R Z7377 u44 44),Z2887,Z2887⟩⟩,⟨⟨(R Z347 u72 72),Z4230,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1368,Z5318,Z1368,Z1368⟩,⟨(R u109 Z2364 109),Z6516,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3094 124),Z7804,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4707,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1510 29),(R Z5474 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),Z6769,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3335⟩,⟨⟨Z983,(R (R Z4820 u8 8) u72 72),Z983,Z983⟩,⟨Z1857,(R Z5719 u96 96),Z1857,Z1857⟩,⟨Z2757,Z7043,Z2757,Z2757⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3990 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),(R Z5146 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2214 u35 35) u44 44),Z6196,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z2965,Z7540,Z2965,Z2965⟩⟩,⟨⟨Z476,(R Z4343 u106 106),Z476,Z476⟩,⟨Z1406,Z5343,Z1406,Z1406⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6568 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7839 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R Z4764 u8 8) u72 72),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1594 93),Z5526,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),(R Z6817 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3451⟩,⟨⟨(R u24 Z1000 24),(R (R Z4839 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1936,(R Z5796 u106 106),Z1936,Z1936⟩,⟨Z2780,(R Z7208 u44 44),Z2780,Z2780⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),(R (R Z4864 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R u103 Z2827 103),Z7267,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z247,(R (R Z4030 u8 8) u72 72),Z247,Z247⟩,⟨(R u93 Z1287 93),Z5229,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2313 109),(R Z6292 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3028 124),(R Z7629 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z555,Z4506,Z555,Z555⟩,⟨(R (R Z1460 u76 76) u96 96),Z5388,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u49 Z2491 49),Z6664,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z923,(R (R Z4787 u8 8) u72 72),Z923,Z923⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z5599 u96 96),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2664,Z6869,Z2664,Z2664⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3845,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1099 24),(R (R Z4892 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2047,Z6040,Z2047,Z2047⟩,⟨(R u24 Z2853 24),(R Z7346 u44 44),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4163 u106 106),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1343,Z5272,Z1343,Z1343⟩,⟨(R u45 Z2332 45),(R Z6424 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3082 124),(R Z7751 u44 44),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4650 u106 106),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1497 93),(R Z5443 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),Z6714,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u124 Z3307 124)⟩,⟨⟨Z958,(R (R (R Z4806 u8 8) u72 72) u106 106),Z958,Z958⟩,⟨Z1837,Z5670,Z1837,Z1837⟩,⟨Z2731,Z6924,Z2731,Z2731⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1155 24),Z5089,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2122 109),Z6132,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2892 u88 88),(R Z7387 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4251,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z5328,Z1380,Z1380⟩,⟨(R u45 Z2385 45),(R Z6532 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3098 124),(R Z7811 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z724,(R (R Z4751 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1556 29),Z5497,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),(R Z6778 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3352⟩,⟨⟨Z988,(R (R Z4825 u8 8) u72 72),Z988,Z988⟩,⟨Z1864,(R (R Z5732 u96 96) u106 106),Z1864,Z1864⟩,⟨Z2768,(R Z7106 u64 64),Z2768,Z2768⟩,Z3677⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z3997 u8 8) u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 Z1203 24),Z5163,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u99 Z2223 99),Z6216,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u124 Z2976 124),(R Z7546 u44 44),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z502,(R Z4427 u96 96),Z502,Z502⟩,⟨Z1410,Z5350,Z1410,Z1410⟩,⟨(R (R Z2456 u44 44) u64 64),Z6612,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3176⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4769 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1617 24),(R (R Z5535 u96 96) u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2605 113),Z6833,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3458⟩,⟨⟨Z1004,(R (R Z4844 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1943,Z5803,Z1943,Z1943⟩,⟨Z2784,Z7219,Z2784,Z2784⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u88 88),(R (R Z4870 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5992,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2831,(R (R Z7277 u44 44) u64 64),Z2831,Z2831⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4042 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1304,Z5238,Z1304,Z1304⟩,⟨(R u109 Z2318 109),Z6364,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3032 124),(R Z7696 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4527 u96 96) u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1473 29),Z5417,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2499 49),Z6676,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3260⟩,⟨⟨Z927,(R (R (R Z4792 u8 8) u72 72) u106 106),Z927,Z927⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5616,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u124 Z2671 124),(R Z6877 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3852,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1111 24),(R (R Z4897 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2059 103),Z6072,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2867,Z7356,Z2867,Z2867⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4190,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1353,Z5283,Z1353,Z1353⟩,⟨(R u45 Z2336 45),Z6436,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3086 124),(R Z7762 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4666 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5455 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R Z6747 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3319⟩,⟨⟨Z967,(R (R Z4811 u8 8) u72 72),Z967,Z967⟩,⟨(R u99 Z1847 99),Z5676,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2748,(R Z6991 u64 64),Z2748,Z2748⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,Z5106,Z1186,Z1186⟩,⟨Z2156,Z6152,Z2156,Z2156⟩,⟨(R u113 Z2928 113),(R Z7494 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4266,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1385,Z5334,Z1385,Z1385⟩,⟨(R u45 Z2398 45),Z6548,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3102 124),(R (R Z7822 u44 44) u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4755 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),(R Z5514 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2556 113),(R Z6799 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3375⟩,⟨⟨Z992,(R (R Z4829 u8 8) u72 72),Z992,Z992⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5741 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2772,Z7165,Z2772,Z2772⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4003 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1210 24),Z5194,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u99 Z2230 99),Z6240,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u124 Z2987 124),(R Z7556 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4447,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1414,Z5361,Z1414,Z1414⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6626 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4773 u8 8) u72 72) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5541 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6842,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3465⟩,⟨⟨(R u24 Z1008 24),(R (R (R Z4849 u8 8) u72 72) u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1956,(R Z5848 u106 106),Z1956,Z1956⟩,⟨Z2789,Z7240,Z2789,Z2789⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R (R Z4855 u8 8) u72 72) u96 96),Z1023,Z1023⟩,⟨Z1966,Z5956,Z1966,Z1966⟩,⟨(R u103 Z2816 103),Z7249,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4011 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5209,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u124 Z2276 124),Z6264,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3012,(R Z7605 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z522 12),Z4466,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1424,(R Z5375 u106 106),Z1424,Z1424⟩,⟨(R u80 Z2476 80),(R Z6640 u44 44),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3206 u94 94)⟩,⟨⟨Z904,(R (R Z4779 u8 8) u72 72),Z904,Z904⟩,⟨Z1736,(R Z5568 u106 106),Z1736,Z1736⟩,⟨(R Z2650 u60 60),(R Z6856 u44 44),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6006,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2841,Z7312,Z2841,Z2841⟩⟩,⟨⟨Z291,Z4125,Z291,Z291⟩,⟨Z1327,Z5252,Z1327,Z1327⟩,⟨(R u109 Z2324 109),Z6388,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,(R (R Z7717 u44 44) u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z567 12),(R Z4551 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1490 93),Z5434,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3293⟩,⟨⟨Z932,(R (R Z4798 u8 8) u72 72),Z932,Z932⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5624,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2681,Z6904,Z2681,Z2681⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5064,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2068,Z6088,Z2068,Z2068⟩,⟨Z2878,Z7371,Z2878,Z2878⟩⟩,⟨⟨(R u103 Z344 103),Z4218,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1359 u94 94),Z5314,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2358 109),Z6504,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3091 124),(R Z7801 u44 44),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4691,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),Z5464,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),Z6758,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3328⟩,⟨⟨Z979,(R (R Z4816 u8 8) u72 72),Z979,Z979⟩,⟨(R u99 Z1853 99),Z5703,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2754,(R Z7017 u44 44),Z2754,Z2754⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3983 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),(R Z5139 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2210 u35 35) u44 44),Z6184,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z2946,(R Z7521 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z471 12),Z4310,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1396,Z5340,Z1396,Z1396⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6565 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7833,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4761 u8 8) u72 72) u106 106),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1591 93),Z5522,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),Z6810,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3427⟩,⟨⟨Z997,(R (R Z4836 u8 8) u72 72),Z997,Z997⟩,⟨Z1924,Z5759,Z1924,Z1924⟩,⟨Z2777,(R Z7187 u64 64),Z2777,Z2777⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1030,Z1030⟩,⟨Z1972,Z5968,Z1972,Z1972⟩,⟨(R u103 Z2821 103),Z7253,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1278,Z5220,Z1278,Z1278⟩,⟨(R u45 Z2298 45),Z6280,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3021 u60 60),(R (R Z7617 u44 44) u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z550,(R Z4486 u106 106),Z550,Z550⟩,⟨(R u124 Z1443 124),Z5381,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u80 Z2481 80),(R (R Z6652 u44 44) u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3211⟩,⟨⟨Z920,(R (R Z4784 u8 8) u72 72),Z920,Z920⟩,⟨(R (R Z1759 u97 97) u106 106),Z5589,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R Z2654 u60 60),(R Z6863 u44 44),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,(R (R (R Z4888 u8 8) u72 72) u106 106),Z1091,Z1091⟩,⟨Z2041,Z6020,Z2041,Z2041⟩,⟨(R u24 Z2847 24),(R Z7331 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z295 u72 72),Z4143,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1335,(R (R Z5261 u96 96) u106 106),Z1335,Z1335⟩,⟨Z2329,Z6408,Z2329,Z2329⟩,⟨(R u124 Z3079 124),(R Z7747 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4602,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5439,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),(R Z6708 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u124 Z3301 124)⟩,⟨⟨Z941,(R (R (R Z4802 u8 8) u72 72) u96 96),Z941,Z941⟩,⟨Z1830,(R Z5661 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2714 113),(R Z6910 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3591⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,⟨(R (R Z1147 u88 88) u94 94),Z5078,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2083,Z6116,Z2083,Z2083⟩,⟨(R Z2889 u88 88),(R Z7380 u44 44),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z406,Z4239,Z406,Z406⟩,⟨Z1369,Z5323,Z1369,Z1369⟩,⟨(R u109 Z2365 109),Z6520,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3095 124),(R Z7807 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u80 Z710 80),Z4719,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1553,Z5477,Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z6771,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3337⟩,⟨⟨Z984,(R (R Z4821 u8 8) u72 72),Z984,Z984⟩,⟨Z1858,(R Z5721 u96 96),Z1858,Z1858⟩,⟨Z2762,Z7045,Z2762,Z2762⟩,Z3666⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z3991 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1199 u88 88),(R Z5158 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u99 Z2217 99),Z6204,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z2968 u60 60),Z7542,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z478,Z4418,Z478,Z478⟩,⟨Z1407,(R Z5345 u106 106),Z1407,Z1407⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6602 u44 44),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7844,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z4766 u8 8) u72 72),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u93 Z1595 93),Z5530,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2590 49),Z6829,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3452⟩,⟨⟨(R u24 Z1001 24),(R (R Z4840 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1937,(R Z5798 u106 106),Z1937,Z1937⟩,⟨Z2781,Z7209,Z2781,Z2781⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),(R (R Z4866 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1976,Z5980,Z1976,Z1976⟩,⟨Z2828,(R Z7271 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z256,(R (R Z4031 u8 8) u72 72),Z256,Z256⟩,⟨(R u93 Z1292 93),Z5231,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2314 109),Z6350,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3029 124),Z7689,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z556,Z4507,Z556,Z556⟩,⟨(R u29 Z1469 29),(R Z5401 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2493 49),Z6668,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z924,(R (R (R Z4788 u8 8) u72 72) u96 96),Z924,Z924⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z5606 u96 96),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u124 Z2665 124),Z6871,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,(R (R Z4893 u8 8) u72 72),Z1102,Z1102⟩,⟨(R (R Z2053 u8 8) u39 39),Z6048,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u24 Z2856 24),(R Z7352 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z300,Z4167,Z300,Z300⟩,⟨Z1347,(R Z5278 u106 106),Z1347,Z1347⟩,⟨(R u45 Z2333 45),Z6426,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3083 124),(R (R Z7753 u44 44) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4651 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),Z5445,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6721,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,(R Z3314 u96 96)⟩,⟨⟨Z959,(R (R Z4807 u8 8) u72 72),Z959,Z959⟩,⟨(R Z1844 u44 44),Z5671,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2734,(R Z6925 u44 44),Z2734,Z2734⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1158 24),Z5093,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2128 109),Z6140,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),Z7390,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4253,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z5329 u96 96),Z1381,Z1381⟩,⟨(R u45 Z2386 45),Z6540,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3099 124),(R Z7814 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4752 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1557 29),Z5504,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2553 113),Z6793,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3357⟩,⟨⟨Z989,(R (R Z4826 u8 8) u72 72),Z989,Z989⟩,⟨Z1870,(R (R Z5734 u96 96) u106 106),Z1870,Z1870⟩,⟨Z2769,(R Z7121 u44 44),Z2769,Z2769⟩,Z3679⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z3998 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1205 24),Z5164,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u99 Z2224 99),Z6220,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2979,(R Z7547 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R Z506 u76 76),Z4433,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1411,Z5351,Z1411,Z1411⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6616,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4770 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5536 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R Z6838 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3460⟩,⟨⟨Z1005,(R (R Z4845 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1945,Z5805,Z1945,Z1945⟩,⟨Z2785,(R Z7220 u44 44),Z2785,Z2785⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u88 88),(R (R Z4871 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6000,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u103 Z2832 103),Z7278,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z281,(R (R Z4043 u8 8) u72 72),Z281,Z281⟩,⟨Z1307,Z5243,Z1307,Z1307⟩,⟨(R u109 Z2319 109),(R Z6376 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3033 124),(R Z7705 u44 44),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4530 u96 96),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1475 29),Z5421,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2502 49),Z6680,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3261⟩,⟨⟨Z928,(R (R Z4793 u8 8) u72 72),Z928,Z928⟩,⟨(R u99 Z1799 99),(R Z5618 u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u124 Z2672 124),(R Z6880 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R (R Z4899 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u103 Z2061 103),(R Z6074 u44 44),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2868,Z7358,Z2868,Z2868⟩⟩,⟨⟨Z340,Z4199,Z340,Z340⟩,⟨(R Z1354 u94 94),(R Z5294 u106 106),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2337 45),Z6440,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3087 124),(R Z7797 u44 44),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4670 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5458 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),Z6753,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3320⟩,⟨⟨Z968,(R (R Z4812 u8 8) u72 72),Z968,Z968⟩,⟨(R u99 Z1848 99),Z5678,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2749,(R Z6994 u44 44),Z2749,Z2749⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,Z5111,Z1187,Z1187⟩,⟨(R Z2157 u44 44),Z6156,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2933 113),Z7495,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4270 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,Z5335,Z1388,Z1388⟩,⟨(R u109 Z2409 109),Z6552,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3103 124),(R Z7825 u44 44),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4756 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),Z5515,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),Z6800,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3382⟩,⟨⟨Z993,(R (R (R Z4831 u8 8) u72 72) u106 106),Z993,Z993⟩,⟨(R u109 Z1905 109),(R Z5742 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,(R Z7169 u64 64),Z2773,Z2773⟩,Z3708⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4006 u8 8) u72 72) u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1212 24),Z5199,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u99 Z2232 99),Z6244,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2990,Z7559,Z2990,Z2990⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4450,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u12 Z1416 12),(R Z5363 u96 96),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u80 Z2470 80),(R Z6628 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3183⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4774 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z5542,Z1712,Z1712⟩,⟨(R u113 Z2616 113),Z6843,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3467⟩,⟨⟨Z1009,(R (R (R Z4850 u8 8) u72 72) u96 96),Z1009,Z1009⟩,⟨Z1960,(R Z5852 u106 106),Z1960,Z1960⟩,⟨Z2796,(R Z7241 u44 44),Z2796,Z2796⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1024,(R (R (R Z4857 u8 8) u72 72) u96 96),Z1024,Z1024⟩,⟨Z1967,Z5960,Z1967,Z1967⟩,⟨Z2817,(R Z7250 u44 44),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4014 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5210,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u124 Z2285 124),(R Z6268 u44 44),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3016,Z7606,Z3016,Z3016⟩⟩,⟨⟨Z529,Z4467,Z529,Z529⟩,⟨(R u12 Z1425 12),Z5377,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u80 Z2477 80),(R Z6644 u44 44),(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R Z3207 u94 94)⟩,⟨⟨Z906,(R (R Z4780 u8 8) u72 72),Z906,Z906⟩,⟨Z1737,Z5573,Z1737,Z1737⟩,⟨Z2651,Z6857,Z2651,Z2651⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4884 u8 8) u72 72) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6008,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2843,Z7318,Z2843,Z2843⟩⟩,⟨⟨Z292,Z4138,Z292,Z292⟩,⟨Z1328,Z5256,Z1328,Z1328⟩,⟨(R u109 Z2325 109),Z6392,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,Z7725,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z568 12),Z4554,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1491 93),(R Z5436 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),Z6696,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u124 Z3295 124)⟩,⟨⟨Z933,(R (R Z4799 u8 8) u72 72),Z933,Z933⟩,⟨(R u99 Z1811 99),(R Z5653 u96 96),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u49 Z2682 49),Z6906,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5075,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2070,Z6092,Z2070,Z2070⟩,⟨Z2880,Z7372,Z2880,Z2880⟩⟩,⟨⟨(R u103 Z345 103),(R Z4226 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,(R Z5316 u96 96),Z1360,Z1360⟩,⟨(R u109 Z2359 109),(R Z6508 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3092 124),(R (R Z7802 u44 44) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4702,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),Z5469,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),(R Z6763 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3331⟩,⟨⟨Z980,(R (R Z4817 u8 8) u72 72),Z980,Z980⟩,⟨(R u99 Z1854 99),(R Z5716 u96 96),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2755,(R (R Z7021 u44 44) u64 64),Z2755,Z2755⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3985 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R Z5142 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2211 u35 35) u44 44),Z6192,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨Z2952,Z7523,Z2952,Z2952⟩⟩,⟨⟨(R u12 Z472 12),Z4330,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1400,(R Z5341 u96 96),Z1400,Z1400⟩,⟨(R u109 Z2420 109),(R Z6566 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7835,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R Z4762 u8 8) u72 72),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1592 93),Z5523,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),(R Z6811 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3433⟩,⟨⟨Z998,(R (R Z4837 u8 8) u72 72),Z998,Z998⟩,⟨Z1930,Z5782,Z1930,Z1930⟩,⟨Z2778,Z7205,Z2778,Z2778⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,(R (R Z4862 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1973,Z5974,Z1973,Z1973⟩,⟨Z2822,(R Z7265 u44 44),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4025 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),Z5223,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2302 45),Z6284,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3023 u60 60),(R Z7622 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z551,(R Z4487 u106 106),Z551,Z551⟩,⟨(R u124 Z1448 124),(R Z5383 u106 106),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2482,Z6656,Z2482,Z2482⟩,Z3228⟩,⟨⟨Z921,(R (R Z4785 u8 8) u72 72),Z921,Z921⟩,⟨(R (R Z1760 u97 97) u106 106),Z5597,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u124 Z2659 124),(R Z6864 u44 44),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z4889 u8 8) u72 72),Z1095,Z1095⟩,⟨Z2042,Z6024,Z2042,Z2042⟩,⟨(R u24 Z2850 24),Z7343,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4146 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,(R Z5264 u96 96),Z1341,Z1341⟩,⟨(R u45 Z2330 45),Z6412,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3080 124),(R Z7748 u44 44),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4605,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1495 93),Z5441,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),(R Z6710 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u124 Z3302 124)⟩,⟨⟨Z953,(R (R Z4803 u8 8) u72 72),Z953,Z953⟩,⟨Z1831,(R Z5662 u96 96),Z1831,Z1831⟩,⟨(R u113 Z2719 113),Z6911,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1148,Z5079,Z1148,Z1148⟩,⟨(R u45 Z2084 45),Z6120,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2890 u88 88),(R (R Z7382 u44 44) u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u1 Z408 1),Z4246,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,Z5325,Z1370,Z1370⟩,⟨Z2382,Z6524,Z2382,Z2382⟩,⟨(R u124 Z3096 124),Z7808,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4730,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1554 29),Z5479,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),(R Z6772 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3339⟩,⟨⟨Z985,(R (R Z4822 u8 8) u72 72),Z985,Z985⟩,⟨Z1859,(R Z5723 u96 96),Z1859,Z1859⟩,⟨Z2763,Z7047,Z2763,Z2763⟩,Z3671⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z3994 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1200,Z5159,Z1200,Z1200⟩,⟨Z2219,(R Z6208 u44 44),Z2219,Z2219⟩,⟨(R Z2970 u60 60),Z7544,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z484,Z4422,Z484,Z484⟩,⟨Z1408,Z5347,Z1408,Z1408⟩,⟨(R u109 Z2424 109),(R Z6604 u44 44),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3158,Z7846,Z3158,Z3158⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R Z4767 u8 8) u72 72),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R Z1604 u96 96),Z5531,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2602 113),Z6831,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3454⟩,⟨⟨(R u24 Z1002 24),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1940,(R Z5800 u106 106),Z1940,Z1940⟩,⟨Z2782,Z7212,Z2782,Z2782⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),(R (R Z4867 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5988,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u103 Z2829 103),(R Z7272 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z267,(R (R Z4034 u8 8) u72 72),Z267,Z267⟩,⟨(R u93 Z1293 93),Z5233,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2315 109),Z6352,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3030 124),(R Z7690 u44 44),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z557,Z4511,Z557,Z557⟩,⟨(R u29 Z1471 29),Z5406,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2495 49),(R Z6670 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3258⟩,⟨⟨Z925,(R (R Z4789 u8 8) u72 72),Z925,Z925⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5612,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u124 Z2668 124),(R Z6873 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1107 24),(R (R Z4894 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2057 103),Z6052,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u24 Z2859 24),Z7354,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z321 u8 8),Z4182,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1348,Z5279,Z1348,Z1348⟩,⟨(R u45 Z2334 45),Z6428,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3084 124),(R Z7758 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4654 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u93 Z1499 93) u94 94),(R Z5447 u106 106),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨Z2522,(R Z6724 u44 44),Z2522,Z2522⟩,Z3317⟩,⟨⟨Z960,(R (R Z4808 u8 8) u72 72),Z960,Z960⟩,⟨(R u99 Z1845 99),(R Z5673 u106 106),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2742,Z6951,Z2742,Z2742⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1160,Z5103,Z1160,Z1160⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6144 u44 44),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u113 Z2921 113),Z7490,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4254,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z5330,Z1383,Z1383⟩,⟨(R u45 Z2394 45),(R Z6541 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3100 124),(R Z7818 u44 44),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4753 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),Z5508,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z6795,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3359⟩,⟨⟨(R u24 Z990 24),(R (R (R Z4827 u8 8) u72 72) u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1871,(R (R Z5736 u96 96) u106 106),Z1871,Z1871⟩,⟨Z2770,(R Z7145 u44 44),Z2770,Z2770⟩,Z3691⟩⟩,⟨⟨⟨Z177,(R (R Z3999 u8 8) u72 72),Z177,Z177⟩,⟨(R u24 Z1206 24),(R Z5177 u106 106),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2225,Z6224,Z2225,Z2225⟩,⟨(R u124 Z2983 124),(R (R Z7551 u44 44) u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4442 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1412,(R Z5352 u96 96),Z1412,Z1412⟩,⟨(R (R Z2459 u16 16) u64 64),Z6620,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4771 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5538 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6840,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3462⟩,⟨⟨(R u24 Z1006 24),(R (R Z4847 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1951,Z5806,Z1951,Z1951⟩,⟨Z2786,Z7224,Z2786,Z2786⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R (R Z4872 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2013 103),(R Z6001 u44 44),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2833 103),(R Z7282 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z282,(R (R Z4046 u8 8) u72 72),Z282,Z282⟩,⟨Z1321,(R Z5247 u96 96),Z1321,Z1321⟩,⟨(R u109 Z2320 109),Z6378,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3034 124),Z7706,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4531 u96 96),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1476 29),Z5425,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2505 49),Z6682,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3263⟩,⟨⟨Z929,(R (R Z4794 u8 8) u72 72),Z929,Z929⟩,⟨(R u99 Z1800 99),Z5619,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2673,(R Z6882 u64 64),Z2673,Z2673⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R (R Z4900 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u103 Z2062 103),(R Z6076 u44 44),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2871,Z7360,Z2871,Z2871⟩⟩,⟨⟨(R u103 Z341 103),Z4202,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1355 u94 94),(R Z5296 u106 106),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2338 45),Z6444,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3088 124),(R Z7798 u44 44),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4671 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5460 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),Z6754,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3325⟩,⟨⟨Z969,(R (R Z4813 u8 8) u72 72),Z969,Z969⟩,⟨(R u99 Z1849 99),Z5679,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2750,(R Z7009 u44 44),Z2750,Z2750⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3978 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,Z5118,Z1191,Z1191⟩,⟨(R Z2158 u44 44),Z6164,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2934 113),(R Z7500 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,Z4277,Z455,Z455⟩,⟨Z1391,Z5336,Z1391,Z1391⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6556,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 Z3104 124),(R (R Z7826 u44 44) u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4757 u8 8) u72 72) u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1568 29),Z5517,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2558 113),(R Z6805 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3384⟩,⟨⟨(R u24 Z994 24),(R (R Z4832 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 Z1906 109),(R Z5748 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z7180,Z2774,Z2774⟩,Z3710⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R (R Z4007 u8 8) u72 72) u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1214 24),Z5204,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u99 Z2235 99),Z6252,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z2997 u106 106),(R Z7581 u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z512,Z4451,Z512,Z512⟩,⟨Z1418,(R (R Z5366 u96 96) u106 106),Z1418,Z1418⟩,⟨(R u80 Z2471 80),(R Z6630 u44 44),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3195⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4775 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R Z5552 u106 106),Z1723,Z1723⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6844,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3488⟩,⟨⟨Z1017,(R (R (R (R Z4852 u8 8) u72 72) u96 96) u106 106),Z1017,Z1017⟩,⟨Z1961,Z5858,Z1961,Z1961⟩,⟨Z2802,Z7242,Z2802,Z2802⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3767,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,(R (R (R Z4858 u8 8) u72 72) u96 96),Z1025,Z1025⟩,⟨Z1969,Z5964,Z1969,Z1969⟩,⟨(R u103 Z2819 103),Z7251,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4015 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R Z5215 u106 106),Z1254,Z1254⟩,⟨(R (R Z2290 u76 76) u106 106),Z6272,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3017,(R Z7611 u64 64),Z3017,Z3017⟩⟩,⟨⟨Z531,(R Z4470 u96 96),Z531,Z531⟩,⟨(R u12 Z1430 12),Z5378,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u80 Z2479 80),(R Z6648 u44 44),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3208 u94 94)⟩,⟨⟨Z907,(R (R Z4782 u8 8) u72 72),Z907,Z907⟩,⟨Z1750,Z5575,Z1750,Z1750⟩,⟨(R Z2652 u60 60),Z6860,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2027 103),Z6012,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u24 Z2844 24),Z7322,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z293,Z4139,Z293,Z293⟩,⟨Z1329,Z5257,Z1329,Z1329⟩,⟨(R u109 Z2326 109),Z6396,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3044,(R Z7741 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z573 12),(R Z4593 u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1492 93),Z5437,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),(R Z6700 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u124 Z3296 124)⟩,⟨⟨Z934,(R (R Z4800 u8 8) u72 72),Z934,Z934⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5654 u96 96),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2708 113),Z6907,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5076,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2073,(R Z6100 u64 64),Z2073,Z2073⟩,⟨Z2883,(R Z7376 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u103 Z346 103),(R Z4227 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1363,Z5317,Z1363,Z1363⟩,⟨(R u109 Z2363 109),Z6512,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3093 124),Z7803,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z696,Z4703,Z696,Z696⟩,⟨(R u29 Z1509 29),Z5471,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),Z6768,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3333⟩,⟨⟨Z981,(R (R (R Z4819 u8 8) u72 72) u106 106),Z981,Z981⟩,⟨Z1855,(R (R Z5718 u96 96) u106 106),Z1855,Z1855⟩,⟨Z2756,Z7029,Z2756,Z2756⟩,Z3641⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z3986 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1197 u88 88),(R Z5144 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2212 u44 44),Z6193,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2953,(R Z7539 u44 44),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z475 12),Z4334,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1403,Z5342,Z1403,Z1403⟩,⟨(R u109 Z2421 109),(R Z6567 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7836 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4763 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),(R Z5525 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),Z6812,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3434⟩,⟨⟨Z999,(R (R (R Z4838 u8 8) u72 72) u96 96),Z999,Z999⟩,⟨Z1931,Z5784,Z1931,Z1931⟩,⟨Z2779,Z7207,Z2779,Z2779⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,(R (R Z4863 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1974,Z5976,Z1974,Z1974⟩,⟨(R u103 Z2823 103),Z7266,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z244,(R (R Z4027 u8 8) u72 72),Z244,Z244⟩,⟨(R u93 Z1286 93),Z5226,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2312 45),Z6288,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3026 124),Z7625,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z554,Z4491,Z554,Z554⟩,⟨(R u124 Z1454 124),Z5386,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2490 49),Z6660,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3229⟩,⟨⟨Z922,(R (R Z4786 u8 8) u72 72),Z922,Z922⟩,⟨(R Z1761 u97 97),(R Z5598 u96 96),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u124 Z2663 124),(R (R Z6868 u44 44) u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1096 24),(R (R Z4890 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2044,(R Z6028 u64 64),Z2044,Z2044⟩,⟨Z2852,Z7345,Z2852,Z2852⟩⟩,⟨⟨(R Z297 u72 72),(R Z4162 u106 106),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1342,(R Z5266 u96 96),Z1342,Z1342⟩,⟨(R u45 Z2331 45),Z6420,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3081 124),(R Z7749 u44 44),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4618,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1496 93),Z5442,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),(R Z6712 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3304⟩,⟨⟨Z957,(R (R Z4804 u8 8) u72 72),Z957,Z957⟩,⟨Z1834,Z5667,Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z6912,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1154 24),(R Z5081 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2121 109),Z6128,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2891 u88 88),Z7383,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z4250,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,Z5327,Z1376,Z1376⟩,⟨(R u45 Z2383 45),Z6528,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3097 124),Z7810,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z722 u94 94),Z4731,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1555 29),Z5495,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),Z6773,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3351⟩,⟨⟨Z986,(R (R Z4824 u8 8) u72 72),Z986,Z986⟩,⟨Z1862,(R Z5724 u96 96),Z1862,Z1862⟩,⟨Z2764,Z7087,Z2764,Z2764⟩,Z3672⟩⟩,⟨⟨⟨Z141,(R (R Z3995 u8 8) u72 72),Z141,Z141⟩,⟨(R u24 Z1202 24),Z5161,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u99 Z2220 99),Z6212,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u124 Z2973 124),(R Z7545 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z491,(R Z4426 u96 96),Z491,Z491⟩,⟨Z1409,Z5348,Z1409,Z1409⟩,⟨Z2435,Z6608,Z2435,Z2435⟩,⟨Z3175,(R Z7848 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R Z4768 u8 8) u72 72),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u24 Z1611 24),(R Z5533 u96 96),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6832 u44 44),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3456⟩,⟨⟨Z1003,(R (R Z4843 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1941,(R Z5801 u106 106),Z1941,Z1941⟩,⟨Z2783,Z7217,Z2783,Z2783⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1039,Z1039⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5989,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u103 Z2830 103),(R Z7273 u44 44),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4035 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1299 93),Z5237,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2316 109),Z6360,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3031 124),Z7691,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z558,(R (R Z4526 u96 96) u106 106),Z558,Z558⟩,⟨(R u29 Z1472 29),Z5410,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2497 49),(R Z6672 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3259⟩,⟨⟨Z926,(R (R Z4790 u8 8) u72 72),Z926,Z926⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5615,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u124 Z2669 124),Z6876,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3850,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1108 24),(R (R Z4896 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2058 103),Z6064,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2861 u64 64),(R Z7355 u44 44),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4187,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1349,Z5281,Z1349,Z1349⟩,⟨(R u45 Z2335 45),Z6432,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3085 124),Z7761,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4659 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z5448,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),Z6738,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3318⟩,⟨⟨Z962,(R (R Z4809 u8 8) u72 72),Z962,Z962⟩,⟨(R u99 Z1846 99),Z5674,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2743,(R Z6952 u44 44),Z2743,Z2743⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R Z5104 u96 96),Z1167,Z1167⟩,⟨Z2144,Z6148,Z2144,Z2144⟩,⟨(R u113 Z2927 113),Z7493,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4258,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,Z5331,Z1384,Z1384⟩,⟨(R u45 Z2395 45),(R Z6544 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3101 124),(R Z7820 u44 44),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4754 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5512,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z6798,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3372⟩,⟨⟨Z991,(R (R Z4828 u8 8) u72 72),Z991,Z991⟩,⟨(R Z1894 u39 39),(R Z5739 u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2771,(R (R Z7157 u44 44) u64 64),Z2771,Z2771⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4002 u8 8) u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1208 24),Z5192,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u99 Z2229 99),(R Z6232 u64 64),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u124 Z2985 124),Z7553,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4446,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1413,Z5353,Z1413,Z1413⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6624,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4772 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5540 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6841 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3463⟩,⟨⟨(R u24 Z1007 24),(R (R Z4848 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1953,Z5812,Z1953,Z1953⟩,⟨Z2787,Z7238,Z2787,Z2787⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3813,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1065,(R (R Z4874 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6002 u44 44),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2835,Z7285,Z2835,Z2835⟩⟩,⟨⟨Z283,(R (R Z4047 u8 8) u72 72),Z283,Z283⟩,⟨Z1322,Z5248,Z1322,Z1322⟩,⟨(R u109 Z2322 109),Z6380,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3035 124),(R Z7711 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4546 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),(R Z5432 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2506 113),Z6684,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 Z3291 124)⟩,⟨⟨Z930,(R (R Z4795 u8 8) u72 72),Z930,Z930⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5621,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u124 Z2674 124),Z6884,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,(R (R Z4903 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u103 Z2064 103),Z6080,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2874,(R Z7361 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u103 Z342 103),Z4206,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1356 u94 94),Z5308,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2339 45),(R Z6448 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3089 124),(R Z7799 u44 44),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z671,Z4686,Z671,Z671⟩,⟨(R u29 Z1505 29),(R Z5462 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),Z6756,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3326⟩,⟨⟨Z970,(R (R Z4814 u8 8) u72 72),Z970,Z970⟩,⟨(R u99 Z1851 99),(R Z5689 u106 106),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2751,Z7011,Z2751,Z2751⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3979 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,(R Z5127 u96 96),Z1192,Z1192⟩,⟨(R Z2159 u44 44),(R Z6168 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2939 113),Z7514,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z459,Z4297,Z459,Z459⟩,⟨Z1394,Z5338,Z1394,Z1394⟩,⟨(R u109 Z2411 109),Z6560,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3105,(R (R Z7829 u44 44) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4758 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1569 29),Z5520,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2574,Z6807,Z2574,Z2574⟩,Z3385⟩,⟨⟨(R u24 Z995 24),(R (R Z4833 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5749 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,(R Z7181 u44 44),Z2775,Z2775⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4009 u8 8) u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1216 24),Z5207,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2238,Z6253,Z2238,Z2238⟩,⟨Z2999,Z7582,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z518 12),Z4462,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1419 12),(R Z5367 u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2472,(R Z6632 u44 44),Z2472,Z2472⟩,Z3201⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,Z5553,Z1733,Z1733⟩,⟨Z2628,Z6845,Z2628,Z2628⟩,Z3489⟩,⟨⟨Z1018,(R (R (R Z4853 u8 8) u72 72) u96 96),Z1018,Z1018⟩,⟨Z1962,Z5922,Z1962,Z1962⟩,⟨Z2805,Z7245,Z2805,Z2805⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29897 ok29897)
