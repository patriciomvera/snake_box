import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s35765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 1044953867785797712) (lf 57349)) (node (lf 1062952877763625100) (lf 117660629778496) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990904631520952460) (lf 9150666047623862812768) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722466349) (lf 8560181037701221892104) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 1396180759832092694) (lf 7527136360068471586846) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 135804116164759) (lf 140754333827084) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 972855590743834638) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 13423370312) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 8264952087519248678956) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 127553751547952) (lf 6510338135) (lf 6510338135)) (node (lf 66528306077785) (lf 882795691481890852) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745435783) (lf 109961766567966) (lf 11745435783) (lf 11745435783)) (node (lf 13490512007) (lf 8265105214304626065460) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 138004279394384) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002337) (lf 129749620490288) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 9076861061328427384936) (lf 2483101701)) (node (lf 62125695672361) (lf 136353133035596) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716473473078755400) (lf 137997836484616) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091565) (lf 6051207673089068548108) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758734477) (lf 3162479) (lf 13758734477) (lf 13758734477)) (node (lf 106115288719529) (lf 9298122870339612098590) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288969) (lf 1062934734143586324) (lf 6510288969) (lf 6510288969)) (node (lf 16980582645) (lf 101165002260500) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972860937) (lf 900806791725080606) (lf 5972860937) (lf 5972860937)) (node (lf 12953575583) (lf 8855355984270085161004) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 16845832272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956283609) (lf 101166076510244) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 57727649128457) (lf 131952670539816) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964745) (lf 9150503894947532996662) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908967) (lf 140754334449752) (lf 1908967) (lf 1908967)) (node (lf 9482770506747171700960) (lf 1062957276547874884) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 139654620758136) (lf 64324987412517) (lf 64324987412517)) (node (lf 14161584277) (lf 1098963530357309448) (lf 14161584277) (lf 14161584277)) (node (lf 69826438324271) (lf 1062950676525318156) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745222795) (lf 3375481) (lf 11745222795) (lf 11745222795)) (node (lf 516147) (lf 8855211866882985787432) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 137999715532836) (lf 1007709) (lf 1007709)) (node (lf 66528440148023) (lf 828752501456273430) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14966579351) (lf 963865983540813870) (lf 14966579351) (lf 14966579351)) (node (lf 12953559225) (lf 9371765740242601426990) (lf 12953559225) (lf 12953559225)) (node (lf 827459) (lf 138001863278660) (lf 827459) (lf 827459)) (node (lf 1040507) (lf 972867685371740196) (lf 1040507) (lf 1040507))) (node (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 9150503900445091135552) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807751488355205353373736) (lf 828743704423596040) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3482023) (lf 129754721009772) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (node (lf 134702591025317) (lf 7527055295275178770462) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 891797947766325260) (lf 65426915254343) (lf 65426915254343)) (node (lf 13577312605488242360368) (lf 738668407435853838) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 1466523) (lf 9150485872852442087464) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 137999716040740) (lf 2056403) (lf 2056403)) (node (lf 140204310421719) (lf 882787995705966614) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414894044026257412) (lf 1080976073842098252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940559313576148996) (lf 9298239972726016966702) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1089999768121016514) (lf 138001997496390) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 9445872513899808129212) (lf 12348686384) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 90673421238059478307651620) (lf 123157382692916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 9298239987019668127816) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 140746615554056) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408153) (lf 8707836088069808390212) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 1062977062656868432) (lf 77978150488493595035746308)) (node (lf 11142328850567662002218) (lf 138551351017536) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 13624729743) (lf 9372081019704308629600) (lf 13624729743) (lf 13624729743)) (node (lf 110016382146554406048989228) (lf 1062924286098538504) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 12416639127) (lf 8265042151815214858270) (lf 12416639127) (lf 12416639127)) (node (lf 8191327264458147414166) (lf 1130531059349127182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936103172250681444) (lf 1153040261392826382) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 118208171532423) (lf 14362001475) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592311) (lf 8855256905078282829868) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 10402775088) (lf 6376054815) (lf 6376054815)) (node (lf 1693419988264484952) (lf 1044925280483147812) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15503532167) (lf 131951999451166) (lf 15503532167) (lf 15503532167)) (node (lf 14430036103) (lf 9371954894725486215220) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 16845226064) (lf 16443547813) (lf 16443547813)) (node (lf 141304358969537) (lf 140751984590896) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 11216124835161333678120) (lf 131955757547606) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1513271053890756680) (lf 1130511267736879112) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 130307497500845) (lf 7231862344203410636812) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961448981879698046982) (lf 3309935) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 136902151184565) (lf 9298167906335885885470) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101272279) (lf 738675561106538518) (lf 15101272279) (lf 15101272279)) (node (lf 16712114357) (lf 972878684514615316) (lf 16712114357) (lf 16712114357))) (node (node (lf 253979) (lf 963857187447791646) (lf 253979) (lf 253979)) (node (lf 17114325175) (lf 8855446056262632734764) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457315920) (lf 138004280049768) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905641107641) (lf 882795692287361060) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10920940892388331913224) (lf 95669054717996) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535120437257) (lf 8855446061760190873654) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 140754334580840) (lf 1908841) (lf 1908841)) (node (lf 9482770504547611443392) (lf 1044943977549987910) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1543577607) (lf 1543577607)) (node (lf 11363716799950764785700) (lf 7527028273677414498334) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14564237461) (lf 140747891343368) (lf 14564237461) (lf 14564237461)) (node (lf 62129856946281) (lf 8707754992490189996044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722761) (lf 3187075) (lf 9597722761) (lf 9597722761)) (node (lf 417819) (lf 7379508369780556333096) (lf 417819) (lf 417819)) (node (lf 680011) (lf 1130511269615927332) (lf 680011) (lf 680011)) (node (lf 69826975162423) (lf 7969732112650693017622) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15101075615) (lf 918844280247222307) (lf 15101075615) (lf 15101075615)) (node (lf 565315) (lf 9150485876150976970798) (lf 565315) (lf 565315)) (node (lf 942115) (lf 1130531062973005892) (lf 942115) (lf 942115)) (node (lf 2056435) (lf 1098968476817162276) (lf 2056435) (lf 2056435))) (node (node (lf 11611234443) (lf 112161863598126) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 9371909865326282195008) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 828744803935240200) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211529) (lf 134152767570030) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2751537159) (lf 3424599) (lf 2751537159) (lf 2751537159)) (node (lf 6936804533563976614036) (lf 7379508364282998194206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 972862741059141644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753663525096) (lf 738668409583337486) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3556941843) (lf 10603749406) (lf 3556941843) (lf 3556941843)) (node (lf 2056347) (lf 8855355982071061905448) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 140748495478820) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 972859988790345750) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517145063557) (lf 1144026463994478659) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490495621) (lf 9372080992216517935150) (lf 13490495621) (lf 13490495621)) (node (lf 7047258181) (lf 1130531063107223622) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529086) (lf 12348932144) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 95119232770189) (lf 139650057355316) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 9150548943038434689100) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052578913616040) (lf 972878683709308936) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440927) (lf 9076861041537218084932) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 1108015258624950352) (lf 1138823)) (node (lf 104465350082702) (lf 123158724870216) (lf 104465350082702) (lf 104465350082702)) (node (lf 13557612686) (lf 9372081032898448162936) (lf 13557612686) (lf 13557612686)) (node (lf 132507057873069) (lf 972852293685411848) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 16577388723) (lf 9371846796239801221150) (lf 16577388723) (lf 16577388723)) (node (lf 9076798001593970114710) (lf 698140415546802196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250566708) (lf 828744804740546580) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 963857191810515078) (lf 16107044931) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 135250333057072) (lf 17114603743) (lf 17114603743)) (node (lf 136905775554745) (lf 1107975676205858852) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 126456052433064) (lf 94569274638376) (lf 126456052433064) (lf 126456052433064)) (node (lf 44535120453701) (lf 8265006136212335362102) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 17181925456) (lf 7449944167) (lf 7449944167)) (node (lf 141304224751857) (lf 129749754937392) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 10000343173) (lf 10000343173)) (node (lf 92487031301390908245950482) (lf 131956428636256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 972862740790706184) (lf 1728659) (lf 1728659)) (node (lf 8855504637150434525356) (lf 8560027917512914272268) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480971) (lf 3482023) (lf 10671480971) (lf 10671480971)) (node (lf 1116994424628740264) (lf 9372026940224896368670) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136904298930391) (lf 85222218137622) (lf 136904298930391) (lf 136904298930391)) (node (lf 16443547829) (lf 1153030366190682132) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 1144021518340046878) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 9150666019036560490540) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 16845832302) (lf 141302345474265) (lf 141302345474265)) (node (lf 136904835801273) (lf 882795694300626980) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416524425) (lf 109962706092076) (lf 12416524425) (lf 12416524425)) (node (lf 57730333810761) (lf 9150666024534118629430) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642281) (lf 1108015261108060268) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195139) (lf 129754720993360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3375433) (lf 4764917767) (lf 4764917767)) (node (lf 101716973740181) (lf 7379472335485979164702) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443285653) (lf 698140415009931276) (lf 16443285653) (lf 16443285653)) (node (lf 62129856913457) (lf 1062926485121794060) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9530605704) (lf 3416479) (lf 9530605704) (lf 9530605704)) (node (lf 1548459) (lf 9297978760649094119464) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 137999715794980) (lf 1810635) (lf 1810635)) (node (lf 136905775538391) (lf 972859988790083606) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 352291) (lf 963880284506996808) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 8855401021365870575662) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 138001863524420) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675347516) (lf 8707836070477622345764) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15771984011) (lf 136351119769646) (lf 15771984011) (lf 15771984011)) (node (lf 972888033719779464) (lf 9372026958916594040896) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835899593) (lf 738665108900970504) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178765) (lf 7969885260326791331908) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11342520455) (lf 3277145) (lf 11342520455) (lf 11342520455)) (node (lf 9002857884217955877012) (lf 7379517371482252951582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 1062934733606715404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753663525096) (lf 9076536752677232869390) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 98966046916740) (lf 13087637548) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575917) (lf 9371954888128416448552) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 107762541953072) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968363702) (lf 972859990266806294) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125906229502117) (lf 1144031966183538774) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8265042163909842763828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 138001997742150) (lf 7315693605) (lf 7315693605)) (node (lf 141304358953151) (lf 107757508788272) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 130304812884133) (lf 117659958689846) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 9150666036628746534988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 140749837500424) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 140750776565830) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 873778601320824964) (lf 3424565) (lf 1044953868188581976) (lf 873778601320824964)) (node (lf 35737416622121) (lf 139651399532616) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395977) (lf 698139315229851656) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091621) (lf 1153051256106614792) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988683) (lf 3359083) (lf 11610988683) (lf 11610988683)) (node (lf 9076653869361651925142) (lf 9298077834343338311710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 138001058529300) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549875) (lf 7231862348601457147924) (lf 16980549875) (lf 16980549875))) (node (node (lf 7896026205551422750854) (lf 16912449603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341871) (lf 9150485875051465343020) (lf 8523341871) (lf 8523341871)) (node (lf 2089183) (lf 138001864130628) (lf 2089183) (lf 2089183)) (node (lf 136905775456473) (lf 101166076264484) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1384489) (lf 109962437656616) (lf 1384489) (lf 1384489)) (node (lf 48933703852103) (lf 9298059833138968330294) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 118757658574936) (lf 7449927751) (lf 7449927751)) (node (lf 141304224686273) (lf 891820490707484740) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 136355548954736) (lf 12282388627) (lf 12282388627)) (node (lf 14564352197) (lf 1062934733338279944) (lf 14564352197) (lf 14564352197)) (node (lf 69826572574827) (lf 891789696731316236) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1171591) (lf 3309941) (lf 1171591) (lf 1171591)) (node (lf 499763) (lf 6641602578033813061672) (lf 499763) (lf 499763)) (node (lf 16711885001) (lf 85222218383382) (lf 16711885001) (lf 16711885001)) (node (lf 69827109511271) (lf 8560262109091584475156) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 10551960982613777399822) (lf 900827139401121836) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702576) (lf 7084369475098456277038) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564942040) (lf 17181925560) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9187586568371679461560) (lf 7969885242734605287460) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 128105521160357) (lf 131952938975276) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 8265042170506912530496) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 135250333057134) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326211) (lf 140751985377368) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 9297933719155262193694) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098997070428668052) (lf 101165472776204) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 62129722499121) (lf 1153040261258608652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570224147) (lf 3539325) (lf 5570224147) (lf 5570224147)) (node (lf 1564843) (lf 9150449844055423057960) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1130531060825522212) (lf 1827019) (lf 1827019)) (node (lf 140204444672183) (lf 972878684648833046) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 24741763391493) (lf 1144024269602144328) (lf 24741763391493) (lf 24741763391493)) (node (lf 1613893) (lf 9150593962542034059310) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1130538759554515012) (lf 1892547) (lf 1892547)) (node (lf 141304224719069) (lf 1107975676206366756) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9150548940839411433544) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 101164196954120) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244303) (lf 1044942872669454404) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261111941) (lf 3375457) (lf 110512261111941) (lf 110512261111941)) (node (lf 1396149973036711958) (lf 9150404802561591132190) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 122610110881943) (lf 1098963530625744908) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662547) (lf 140747018207246) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691241495) (lf 12080144436) (lf 3691241495) (lf 3691241495)) (node (lf 8389107757) (lf 9150368781461153497132) (lf 8389107757) (lf 8389107757)) (node (lf 1810637) (lf 10402529328) (lf 1810637) (lf 1810637)) (node (lf 2039929) (lf 140747555586070) (lf 2039929) (lf 2039929))) (node (node (lf 1026915284316102788) (lf 95668115193886) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12027736542807803314182) (lf 9371846808334429126708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906709733) (lf 140754334302278) (lf 15906709733) (lf 15906709733)) (node (lf 1153061709118423230) (lf 1062958370958917680) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1062952877763674276) (lf 138550679928886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 9372062994310682837068) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 8560172030501967134728) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326245) (lf 1153040265150922822) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 1062968266563715152) (lf 286725)) (node (lf 1433647) (lf 123158187999296) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 9298240000213807661152) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792429645) (lf 1153030365385375752) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 12416639155) (lf 7896071241543333707806) (lf 12416639155) (lf 12416639155)) (node (lf 122609976533143) (lf 85221681004558) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727597867123) (lf 1044913185855504398) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118208171532435) (lf 13690830915) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 8855247897879028072492) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 138004279394352) (lf 8523620447) (lf 8523620447)) (node (lf 13872496543863466164312) (lf 891802890870849572) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15503581353) (lf 112160789856286) (lf 15503581353) (lf 15503581353)) (node (lf 127008023060679) (lf 8855446060660679245876) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 129752774836304) (lf 15906676933) (lf 15906676933)) (node (lf 141304359002305) (lf 7382630448) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 1153051262549065832) (lf 4630585349)) (node (lf 62126769446957) (lf 138552156323916) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513262256791060552) (lf 101165472743432) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507057627309) (lf 1153003977374351372) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891447050372) (lf 3211631) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136902151184567) (lf 9371909846634584522782) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967257) (lf 85222084165652) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028021) (lf 972858889278455828) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 153933104447496) (lf 900827138461597726) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114341567) (lf 9150503889449974857772) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 118759605100632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956283577) (lf 1098979475154960420) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1333091880732491784) (lf 136350717116456) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 57729259986953) (lf 9298077847537477845046) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1062977065811017832) (lf 16577781959) (lf 16577781959)) (node (lf 9482770506747171700928) (lf 140750643200068) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987412501) (lf 139654889193596) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443482329) (lf 1130537656016338952) (lf 16443482329) (lf 16443482329)) (node (lf 110621361578709332567834670) (lf 140749837533196) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671480967) (lf 3408249) (lf 10671480967) (lf 10671480967)) (node (lf 516123) (lf 9297933724652820332584) (lf 516123) (lf 516123)) (node (lf 761883) (lf 101166076878884) (lf 761883) (lf 761883)) (node (lf 69826975260759) (lf 7231862349700968775702) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8191210140077751713934) (lf 900827140072210486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559293) (lf 8265006131814288850990) (lf 17248559293) (lf 17248559293)) (node (lf 843811) (lf 972885282054144068) (lf 843811) (lf 843811)) (node (lf 1007723) (lf 1044925280483409956) (lf 1007723) (lf 1007723))) (node (node (lf 3154485291) (lf 100067235512366) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 8265105220901695832128) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803303) (lf 7305577260705321746440) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 1099008063799459948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3342675) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 8264925058224903012382) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1130512367516958732) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312604388730732592) (lf 828752500919402510) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 9298059825442386935848) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1098968479434702884) (lf 1728667) (lf 1728667)) (node (lf 140204310421687) (lf 8560172038198548529174) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517413531813) (lf 1117004870861127756) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940561512599404548) (lf 9372026949020989390894) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 972886381565771846) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 118759604551728) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 90673421184014633310388236) (lf 131953475846196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1925323) (lf 9372026963314640552008) (lf 1925323) (lf 1925323)) (node (lf 8855486620552901755048) (lf 882806691161735176) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424537) (lf 972885279034245188) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 127550731649104) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 139650862661696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966907023) (lf 9298276037806919712880) (lf 14966907023) (lf 14966907023)) (node (lf 110016824868412175078228012) (lf 140746615816200) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624270987) (lf 3260771) (lf 13624270987) (lf 13624270987)) (node (lf 16577405111) (lf 8855337962174994251806) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002144061571222) (lf 1062934733740933134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434676557187077582389300) (lf 1153049057485979662) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 118209782210711) (lf 15033172003) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 9371765739143089799212) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 16845226032) (lf 8523603999) (lf 8523603999)) (node (lf 1693419988130267224) (lf 1062939679261065252) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12282355847) (lf 136350046027806) (lf 12282355847) (lf 12282355847)) (node (lf 15503777927) (lf 9150666023434607001652) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 138005084799056) (lf 15369543845) (lf 15369543845)) (node (lf 141304358904033) (lf 1062977062656868400) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 11216124835161333661736) (lf 136353804124246) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12470512451469747699730) (lf 1130512367248523272) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104127393965) (lf 7305649320498383061004) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1215988393071165446) (lf 3342703) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 136901614280873) (lf 9371954882630858309662) (lf 136901614280873) (lf 136901614280873)) (node (lf 14564384969) (lf 85222217875478) (lf 14564384969) (lf 14564384969)) (node (lf 16980549861) (lf 140749837598740) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302683) (lf 1080950779504255006) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 9150593961442522431532) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401323098192) (lf 129754721378412) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956185305) (lf 7969876235535350530084) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416524453) (lf 98967589650476) (lf 12416524453) (lf 12416524453)) (node (lf 57730333745221) (lf 9150593966940080570422) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 129752774852716) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482761497348356702400) (lf 140750777417798) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 4764803079) (lf 4764803079)) (node (lf 11363716799950764785684) (lf 8264898036627138740254) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16443449493) (lf 140754333794312) (lf 16443449493) (lf 16443449493)) (node (lf 62129856946257) (lf 1153030365653811212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171597) (lf 3219847) (lf 1171597) (lf 1171597)) (node (lf 94905178124558540946620442) (lf 8264952085320225423400) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 891802896575283236) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975031351) (lf 8560027923010472411158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1843393) (lf 918844288233209928) (lf 1843393) (lf 1843393)) (node (lf 581699) (lf 9298059828740921819182) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1062957274601717828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056427) (lf 1107975676206120996) (lf 2056427) (lf 2056427))) (node (node (lf 15772000427) (lf 117659421818926) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 8855446067257749012544) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 7305586267904576503816) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227913) (lf 17181376622) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4899020805) (lf 3490135) (lf 4899020805) (lf 4899020805)) (node (lf 9002857885867424759972) (lf 8264952079822667284510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 1130522263121756172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175169768) (lf 8560027918612425900046) (lf 16175169768) (lf 16175169768))) (node (node (lf 3556941829) (lf 13087522846) (lf 3556941829) (lf 3556941829)) (node (lf 9224227824150015983770) (lf 8855401018067335692328) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 140754334023716) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 1044917583902015510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229469349) (lf 1080981565829988419) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369609413) (lf 8264961099116549947444) (lf 15369609413) (lf 15369609413)) (node (lf 7047258149) (lf 1062958374113345606) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902398014) (lf 134152767569968) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 130303739125925) (lf 105565330604086) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 9298122895628379537484) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 1044936277747367944) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 972886377069412422) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 140753326932048) (lf 1204359)) (node (lf 26941189365801) (lf 131954818023496) (lf 26941189365801) (lf 26941189365801)) (node (lf 14899822734) (lf 698134917183275016) (lf 14899822734) (lf 14899822734)) (node (lf 139104127639757) (lf 1153040260990173192) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217674763) (lf 3228009) (lf 42334217674763) (lf 42334217674763)) (node (lf 12819292311) (lf 7896125284738862252062) (lf 12819292311) (lf 12819292311)) (node (lf 1777753) (lf 738675560972320788) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 675621313334919188) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 963870386419851410) (lf 16107724912) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309023) (lf 7896107278036934131756) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 17181138992) (lf 1827031) (lf 1827031)) (node (lf 141303956300009) (lf 140748494602276) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 126455515512966) (lf 95668786282536) (lf 126455515512966) (lf 126455515512966)) (node (lf 48933166964805) (lf 8855301946572114755638) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 1044953871208480856) (lf 7986815079) (lf 7986815079)) (node (lf 141304224751841) (lf 1108015258624950320) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 136354475212896) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1130522262853320712) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368015970476) (lf 738667312084975628) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11745222795) (lf 3178869) (lf 11745222795) (lf 11745222795)) (node (lf 1116998273120780456) (lf 9298275992726942973982) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 136903762043081) (lf 1044920335768289302) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298276040563618513076) (lf 972858889278717972) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551816850382935736334) (lf 900812289282998307) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702576) (lf 9372026947921477763116) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305049) (lf 138005085356148) (lf 15101305049) (lf 15101305049)) (node (lf 9445854497302812360920) (lf 9002893903664964468772) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15637881001) (lf 112161729380396) (lf 15637881001) (lf 15637881001)) (node (lf 48933703852041) (lf 9298276005921082507318) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129453998121) (lf 1130538762238869612) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227907) (lf 134152767570000) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3539273) (lf 9597689991) (lf 9597689991)) (node (lf 99517816152213) (lf 7527046288075924013086) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854691524) (lf 738675560435449868) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129856716849) (lf 140746884251660) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 1548443) (lf 7527136365566029725736) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 972867689868099620) (lf 2056413) (lf 2056413)) (node (lf 136905775538359) (lf 140747555078166) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 417827) (lf 1080973869248479299) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9150548926545760272430) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1098986071620747332) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675216444) (lf 1044925280886259748) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1053937981860438154) (lf 138550143057966) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1044945627757707400) (lf 8855355999663247949896) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899561) (lf 828752500516749320) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244301) (lf 8560181070686570725444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13490004103) (lf 3359067) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424645268) (lf 7527091324072197799966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 1130533258238197772) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 882783596853985294) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 11677491246) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 9150666016837537234984) (lf 8389140541) (lf 8389140541)) (node (lf 1843421) (lf 138001863180336) (lf 1843421) (lf 1843421)) (node (lf 9372063017957968232630) (lf 1153040261929697302) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 125906229436549) (lf 1135039060579942512) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 8855337974269622157364) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1130537660177088582) (lf 7852564549) (lf 7852564549)) (node (lf 1153061709118619870) (lf 972885277557686320) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 130303739076749) (lf 123157516910646) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 9298239989218691383372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1126029664986939562) (lf 7305793433487435923464) (lf 1126029664986939562) (lf 1126029664986939562)) (node (lf 3195173) (lf 8560262136579375169606) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1089541) (lf 3359031) (lf 1153049062452035672) (lf 1089541)) (node (lf 62125695688745) (lf 117661435084876) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418185) (lf 738675560167014408) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 6051171644292049518604) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472331) (lf 3195245) (lf 13758472331) (lf 13758472331)) (node (lf 106115288719541) (lf 9371864810638310735902) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 882790749048438804) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 7305649324896429572116) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675913) (lf 16913031292) (lf 1543675913) (lf 1543675913)) (node (lf 8523341855) (lf 9298059827641410191404) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 108864000450630) (lf 1826975) (lf 1826975)) (node (lf 136905775456441) (lf 972878685588357156) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 26940786647049) (lf 112161460944936) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874311) (lf 9371846809433940754486) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 1130537661385048152) (lf 7986798663) (lf 7986798663)) (node (lf 141303956250849) (lf 107764488208452) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 16308953267) (lf 138554572243056) (lf 16308953267) (lf 16308953267)) (node (lf 16443449555) (lf 1130533257969762312) (lf 16443449555) (lf 16443449555)) (node (lf 62129856929839) (lf 76971183046668) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11745353871) (lf 3162487) (lf 11745353871) (lf 11745353871)) (node (lf 499755) (lf 7379472340983537303592) (lf 499755) (lf 499755)) (node (lf 1117015867454570696) (lf 140747891458070) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69827109511255) (lf 1153049057888632852) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572064459407374) (lf 918841537910636588) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028272) (lf 8264961095818015064110) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 891820488761327684) (lf 843877) (lf 843877)) (node (lf 9445854497302006923448) (lf 8560181053094384680996) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 128104447385737) (lf 136350985551916) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 9150485886046581620800) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807456308923179341512744) (lf 140754334679156) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3350935) (lf 1062977067757174888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3211601) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447573) (lf 9371720695450234617886) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269451923604) (lf 138001058463756) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 62129454063665) (lf 1153049057351761932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 1564827) (lf 7527172394363048755240) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415)) (node (lf 136905775440087) (lf 1044936278686892054) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29139809902597) (lf 963882476215304259) (lf 29139809902597) (lf 29139809902597)) (node (lf 11953940561512800755778) (lf 9298167915131978907694) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990891) (lf 140750642962500) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131228) (lf 9076897052742051069988) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 59926672416805) (lf 109963242962996) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 9150593976835685220424) (lf 7181279307) (lf 7181279307)) (node (lf 132506789159081) (lf 882780298319101960) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293455) (lf 1062957271447371844) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13490266249) (lf 3408225) (lf 13490266249) (lf 13490266249)) (node (lf 1396180759832092722) (lf 9297978755151535980574) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 135804250415303) (lf 1130537656284774412) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 7969876223440722624526) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838725143) (lf 12214362166) (lf 5838725143) (lf 5838725143)) (node (lf 12953559221) (lf 9371729710346070769708) (lf 12953559221) (lf 12953559221)) (node (lf 2072797) (lf 16844980272) (lf 2072797) (lf 2072797)) (node (lf 66528440393833) (lf 1153055655092715542) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1026919682362613892) (lf 98966650126366) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98531217821732469624815622) (lf 8265060178308352278580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 118757658394704) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443547838) (lf 140750776483888) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1062944631225090188) (lf 139650191573046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 9298167937122211463254) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478765) (lf 1153029265873731592) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424553) (lf 1153049061244076102) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 286727) (lf 3457325) (lf 118754638495824) (lf 286727)) (node (lf 61026184060943) (lf 131954281152576) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 9372026976508780085344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792429613) (lf 972852292208951304) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957911) (lf 8855301933377975222302) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 1130511268139532302) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 140747018469390) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782145171) (lf 13691805772) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091053) (lf 7527091331768779194412) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 129752774836272) (lf 6510338079) (lf 6510338079)) (node (lf 1693419988264583272) (lf 90165322580004) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12282306695) (lf 117658348077086) (lf 12282306695) (lf 12282306695)) (node (lf 118210990497927) (lf 9150593965840568942644) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 138004547862608) (lf 15906676901) (lf 15906676901)) (node (lf 141304358969585) (lf 17180524592) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 1108015258624966764) (lf 2483134469)) (node (lf 62126769446953) (lf 139651667968076) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271052884082760) (lf 138001058430984) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 139104127590605) (lf 738667307924226060) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171471) (lf 3260783) (lf 1171471) (lf 1171471)) (node (lf 136901614297257) (lf 8855446048566051340318) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901705) (lf 140747891441684) (lf 8120901705) (lf 8120901705)) (node (lf 16712114405) (lf 891813891221798932) (lf 16712114405) (lf 16712114405))) (node (node (lf 153937533648916) (lf 918821190502998046) (lf 153937533648916) (lf 153937533648916)) (node (lf 12819292335) (lf 8265105209906579554348) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348696) (lf 138003206307928) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905641238745) (lf 140749837729828) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1333122667527872548) (lf 138549740404776) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 48933703852101) (lf 9371864823832450269238) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023655) (lf 1130533264412213352) (lf 2023655) (lf 2023655)) (node (lf 9482770506747171569856) (lf 108863999836230) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 6715371534432717832222) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832836757) (lf 1107970729612066824) (lf 14832836757) (lf 14832836757)) (node (lf 13503521126143666995246) (lf 882782498147827724) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222791) (lf 3424633) (lf 11745222791) (lf 11745222791)) (node (lf 1007679) (lf 8264925063722461151272) (lf 1007679) (lf 1007679)) (node (lf 778323) (lf 138001058660388) (lf 778323) (lf 778323)) (node (lf 69826975260727) (lf 7305649325995941199894) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1581215) (lf 918834384642424867) (lf 1581215) (lf 1581215)) (node (lf 17248559289) (lf 8855301942174068244526) (lf 17248559289) (lf 17248559289)) (node (lf 942187) (lf 1130522266879852612) (lf 942187) (lf 942187)) (node (lf 2072827) (lf 1062939679261327396) (lf 2072827) (lf 2072827))) (node (node (lf 7181033515) (lf 105564793733166) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147913) (lf 8855401031261475225664) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 666607517010395144) (lf 132506789404873) (lf 132506789404873)) (node (lf 3383707) (lf 1108015263054217324) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3359063) (lf 1630343) (lf 1630343)) (node (lf 103915996881045) (lf 8855220868584682405918) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 85221547048972) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419347177) (lf 7231862345302922264590) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1400987) (lf 7896125290236420390952) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1107975678689460260) (lf 2056395) (lf 2056395)) (node (lf 135805995245751) (lf 1153029266813255702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 95119098552453) (lf 1135019264605519939) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758963909) (lf 9298276001523035996206) (lf 13758963909) (lf 13758963909)) (node (lf 7315726437) (lf 1130522267014070342) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 127555697705008) (lf 2089087) (lf 2089087))) (node (node (lf 90673421238059478307651596) (lf 136351522422836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 9298276015816687157320) (lf 1663115) (lf 1663115)) (node (lf 9150634525732254580904) (lf 891813890416492552) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359007) (lf 1153040265016705092) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 140753058463824) (lf 1204357)) (node (lf 11745452175) (lf 112163608428616) (lf 11745452175) (lf 11745452175)) (node (lf 14899822790) (lf 9372063014101892137072) (lf 14899822790) (lf 14899822790)) (node (lf 139104396091627) (lf 8560262102494514708488) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3309923) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669463) (lf 9150485867354883948574) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 85221681512462) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936103172250681396) (lf 9076861011850404134926) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 118209782145159) (lf 15033172035) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592287) (lf 7527136367765052981292) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 134150821412912) (lf 15101321431) (lf 15101321431)) (node (lf 141303956300021) (lf 90167335845924) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15503646895) (lf 138549069316126) (lf 15503646895) (lf 15503646895)) (node (lf 8486466154191170060422) (lf 7379562420672666271798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 138005219033168) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358904001) (lf 127550731649072) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 85221278613512) (lf 1761491) (lf 1761491)) (node (lf 9298240007368016167116) (lf 738667310071709708) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1215997189164187654) (lf 3375473) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 136902151184553) (lf 9150666011339979096094) (lf 136902151184553) (lf 136902151184553)) (node (lf 16711885015) (lf 138001058545686) (lf 16711885015) (lf 16711885015)) (node (lf 139104664461493) (lf 882786896194338836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269907) (lf 1116979577060089886) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 9298167914032467279916) (lf 17114325167) (lf 17114325167)) (node (lf 15101321433) (lf 138004548485228) (lf 15101321433) (lf 15101321433)) (node (lf 141303956185273) (lf 8560172045895129923620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11342749833) (lf 100067101294636) (lf 11342749833) (lf 11342749833)) (node (lf 48933166948361) (lf 9298167919530025418806) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454227497) (lf 1099008061853302892) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162371) (lf 118759604551760) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3293511) (lf 1543626759) (lf 1543626759)) (node (lf 11363716799950764670996) (lf 9297915704756752678942) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16443482309) (lf 698139315498287116) (lf 16443482309) (lf 16443482309)) (node (lf 62129856946225) (lf 972854491232206860) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171593) (lf 3375485) (lf 1171593) (lf 1171593)) (node (lf 1564861) (lf 9297969753449839362088) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1130512369127571492) (lf 1827037) (lf 1827037)) (node (lf 113038991888536552793096246) (lf 1153011674626949142) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15033958558) (lf 963880277192015907) (lf 15033958558) (lf 15033958558)) (node (lf 614467) (lf 8265060175009817395246) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1130533261996294212) (lf 1892581) (lf 1892581)) (node (lf 2072701) (lf 140748494864420) (lf 2072701) (lf 2072701))) (node (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 9371954901322555981888) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 675614716265152520) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293449) (lf 140753864425588) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899282953) (lf 3539287) (lf 4899282953) (lf 4899282953)) (node (lf 9002857885867424759956) (lf 9371756724247253647390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1044920335097200652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17181843692) (lf 8707601871202370748430) (lf 17181843692) (lf 17181843692))) (node (node (lf 12147925139) (lf 11274838056) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 8855446054063609479208) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 12349300784) (lf 6510321741) (lf 6510321741)) (node (lf 135805189939383) (lf 140747555340310) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125905424130181) (lf 1117010363385823299) (lf 125905424130181) (lf 125905424130181)) (node (lf 13758931077) (lf 7379562419573154644020) (lf 13758931077) (lf 13758931077)) (node (lf 7852630117) (lf 1130533262130511942) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544365527102) (lf 135252279214128) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 130303739125901) (lf 109963377180726) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 8855446073854818779212) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176133265261412394) (lf 1062950676256882696) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490079) (lf 1044943972181082182) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 17180770384) (lf 1597575)) (node (lf 35737416622125) (lf 136352864600136) (lf 35737416622125) (lf 35737416622125)) (node (lf 14899789966) (lf 1130480481410842632) (lf 14899789966) (lf 14899789966)) (node (lf 139104127639725) (lf 1153049057083326472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1207006482449645572) (lf 3309929) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16577454263) (lf 8855355976573503766558) (lf 16577454263) (lf 16577454263)) (node (lf 66526963769431) (lf 1130493676355878932) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114419) (lf 738671705970737172) (lf 16712114419) (lf 16712114419))) (node (node (lf 963870385950048390) (lf 16643981379) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 8265042159511796252716) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 17181925424) (lf 17114587351) (lf 17114587351)) (node (lf 141303956299993) (lf 882806693040783396) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 126456052383878) (lf 98967321215016) (lf 126456052383878) (lf 126456052383878)) (node (lf 57729259987013) (lf 8265042165009354391606) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1130531064315183192) (lf 7047274567) (lf 7047274567)) (node (lf 141304224751809) (lf 140753326932016) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 138553498501216) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1044920334828765192) (lf 14430134419) (lf 14430134419)) (node (lf 9298226494919463764140) (lf 9076536751577721241612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171595) (lf 3195253) (lf 1171595) (lf 1171595)) (node (lf 1116998273120764072) (lf 9372062969021915398174) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15101272265) (lf 1130531059885998102) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 1044916484390387732) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 918841537642201128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702576) (lf 9372080991117006307372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17248821469) (lf 138005219573878) (lf 17248821469) (lf 17248821469)) (node (lf 9445854497302812360888) (lf 9076680879959936892964) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15637749897) (lf 117659287601196) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874249) (lf 9372080996614564446262) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 140754334613612) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293443) (lf 17181376592) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573477) (lf 7895981169550786134046) (lf 134702322573477) (lf 134702322573477)) (node (lf 990910679371776148) (lf 1130493675819008012) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 62129722695761) (lf 8560262104693537964044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 8265006128515753967656) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 1130522264732368932) (lf 1810587) (lf 1810587)) (node (lf 140204444672231) (lf 891813891356016662) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 9298122879135705120814) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1130537660042870852) (lf 1925351) (lf 1925351)) (node (lf 14020088513050138345532) (lf 1153049058962374692) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1417261) (lf 139649654702126) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258696) (lf 9150503904843137646664) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108474212521) (lf 738665111048454152) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162383) (lf 1153030369411907652) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11342520453) (lf 3391835) (lf 11342520453) (lf 11342520453)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 85221547294732) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896979) (lf 78070694674446) (lf 7986896979) (lf 7986896979))) (node (node (lf 2080563219) (lf 13087653934) (lf 2080563219) (lf 2080563219)) (node (lf 4094074925) (lf 7527055302971760164908) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 108862053597232) (lf 15101305037) (lf 15101305037)) (node (lf 9150697582724241866934) (lf 1153049058022850582) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 810742502202318980) (lf 92369580261406) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027736550504451858498) (lf 9150485879449511854132) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564517) (lf 140750777180230) (lf 7852564517) (lf 7852564517)) (node (lf 1153061709118619838) (lf 140750642249776) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 130304812884109) (lf 131953610063926) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 9372026965513663807564) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 882780299124572168) (lf 1941613) (lf 1941613)) (node (lf 3227941) (lf 8707836089169320017990) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 872488965) (lf 3424567) (lf 9076861052532334362712) (lf 872488965)) (node (lf 62126769446959) (lf 123158993305676) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 1130493675550572552) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 7969633027961332547596) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988677) (lf 3244397) (lf 11610988677) (lf 11610988677)) (node (lf 101717107974313) (lf 8855401012569777553438) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120901719) (lf 85222083919892) (lf 8120901719) (lf 8120901719)) (node (lf 16443662517) (lf 738671708118220820) (lf 16443662517) (lf 16443662517))) (node (node (lf 5972877333) (lf 17046683715) (lf 5972877333) (lf 5972877333)) (node (lf 12953575607) (lf 9371846803936382615596) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 138001998348358) (lf 17114587295) (lf 17114587295)) (node (lf 136905775325369) (lf 1044936279626416164) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 57727649128485) (lf 117659019165736) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120453641) (lf 7896125297933001785398) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 1130538760896692312) (lf 16577798375) (lf 16577798375)) (node (lf 141303956250817) (lf 972885284000301124) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 1089971177462849682) (lf 139654083887216) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14564352149) (lf 85221278859272) (lf 14564352149) (lf 14564352149)) (node (lf 69826572574823) (lf 972854491231944716) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302671) (lf 3252619) (lf 1302671) (lf 1302671)) (node (lf 499739) (lf 7527046293573482151976) (lf 499739) (lf 499739)) (node (lf 778333) (lf 140754333909014) (lf 778333) (lf 778333)) (node (lf 69827109511223) (lf 9076861015148939018260) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10671546511) (lf 1080971124496269356) (lf 10671546511) (lf 10671546511)) (node (lf 175926223011888) (lf 8855256906177794457646) (lf 175926223011888) (lf 175926223011888)) (node (lf 876645) (lf 1130512371275055172) (lf 876645) (lf 876645)) (node (lf 9445854496202495295672) (lf 8707755005684329529380) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 128105521160329) (lf 138550008840236) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 9371846814931498893376) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 140754334695542) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3416479) (lf 127555697754216) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171591) (lf 3244369) (lf 1171591) (lf 1171591)) (node (lf 134702859493557) (lf 6715398556030482104350) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269854576788) (lf 882790748511567884) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 13577312605488510992464) (lf 9076861010750892507148) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 2056383) (lf 7896107275837910876200) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 1130533259848810532) (lf 1826971) (lf 1826971)) (node (lf 136905775440055) (lf 1098979474215436310) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88255274378863047984037892) (lf 1008918473160097827) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 9371954891426951331886) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925315) (lf 140754334285892) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131196) (lf 1153056755543883812) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 59926672416781) (lf 112162266251316) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679563) (lf 9371954905720602493000) (lf 1679563) (lf 1679563)) (node (lf 136904835670185) (lf 74772159791112) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326223) (lf 140750642348100) (lf 3326223) (lf 3326223)))) (node (node (node (lf 900812293645844612) (lf 3440993) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11437512784544503578646) (lf 9371765731446508404766) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 1107970729880502284) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 1153029266276384782) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 12885450816) (lf 5838921751) (lf 5838921751)) (node (lf 12953559213) (lf 7379508371979579588652) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 118757658394672) (lf 16980353229) (lf 16980353229)) (node (lf 66528440393817) (lf 1153056754604359702) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1026919682631049348) (lf 100066161770526) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14430052551) (lf 8855355988668131672116) (lf 14430052551) (lf 14430052551)) (node (lf 15638241477) (lf 138003205521488) (lf 15638241477) (lf 15638241477)) (node (lf 141304359002361) (lf 118753162035248) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1062952877763674252) (lf 109964048269376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 9150666042126304673878) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 891787498379329544) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457321) (lf 9076861042636729712710) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 286731) (lf 3359023) (lf 140751984590928) (lf 286731)) (node (lf 61026049810447) (lf 136352327729216) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472097415308) (lf 9372063005305799114848) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792233005) (lf 1044909887320621064) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 12819308727) (lf 7527172388865490616350) (lf 12819308727) (lf 12819308727)) (node (lf 9076798002144061571270) (lf 1044920335231418382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727597867061) (lf 8707836058382994440206) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100615985488007) (lf 14362001443) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 138004547862576) (lf 8523604055) (lf 8523604055)) (node (lf 1693419988264583256) (lf 972867685371478052) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 15503646889) (lf 123155906297886) (lf 15503646889) (lf 15503646889)) (node (lf 15503909063) (lf 9298167918430513791028) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 10402775120) (lf 16443547845) (lf 16443547845)) (node (lf 141304358969569) (lf 1062968266563715120) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 9076897092324469669996) (lf 4630618117)) (node (lf 11216124826914795126824) (lf 123159664394326) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1513271053890756684) (lf 882790748243132424) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 139104127590573) (lf 828752500785184780) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603750411) (lf 3285391) (lf 25840603750411) (lf 25840603750411)) (node (lf 106115288703145) (lf 9150593953745941037086) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691900407449987498056) (lf 140754333892628) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905641205941) (lf 101165002522644) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 153937533648904) (lf 963857187447529502) (lf 153937533648904) (lf 153937533648904)) (node (lf 12819292319) (lf 8855401020266358947884) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 127555698122856) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905641238713) (lf 7305793448880598712356) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1333122667527872520) (lf 139649252048936) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 57729796874309) (lf 9298122883533751631926) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892551) (lf 127553751597160) (lf 1892551) (lf 1892551)) (node (lf 9482770506746634698944) (lf 972886383511928902) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 11363464594523139899412) (lf 7379454321087469649950) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16443449541) (lf 1130538755527983112) (lf 16443449541) (lf 16443449541)) (node (lf 1974385) (lf 7969876222341210996748) (lf 1974385) (lf 1974385))) (node (node (lf 11745353871) (lf 3449251) (lf 11745353871) (lf 11745353871)) (node (lf 417835) (lf 9297942731852075089960) (lf 417835) (lf 417835)) (node (lf 778267) (lf 882795697320525860) (lf 778267) (lf 778267)) (node (lf 69826975162455) (lf 738672807629848598) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1843359) (lf 963870381587324982) (lf 1843359) (lf 1843359)) (node (lf 1153027620231151800) (lf 8855337970971087274030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876579) (lf 1044942876092203076) (lf 876579) (lf 876579)) (node (lf 2089211) (lf 90167336108068) (lf 2089211) (lf 2089211))) (node (node (lf 11745468587) (lf 109962840309806) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 9150548936441364922432) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404841) (lf 675614714117668872) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178761) (lf 140753327554668) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 7084360459103108497438) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 137998105182220) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753663525096) (lf 7305649321597894688782) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 2056363) (lf 8265060171711282511912) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1130538757407031332) (lf 1663131) (lf 1663131)) (node (lf 140204310323415) (lf 1153030366324899862) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125905692598437) (lf 1135019269370642508) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369576645) (lf 9372062977818008420398) (lf 15369576645) (lf 15369576645)) (node (lf 7852597349) (lf 1044943975603830854) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 129754720993328) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 90673421238059478307602444) (lf 138550545711156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 9372062992111659581512) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 101164197216264) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408159) (lf 1153049061109858372) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3260721) (lf 129749754937424) (lf 1597573)) (node (lf 12819226767) (lf 117661166649416) (lf 12819226767) (lf 12819226767)) (node (lf 122059348295822) (lf 9372081028500401651824) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507057873101) (lf 8707836055084459556872) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388631) (lf 9298059819944828796958) (lf 12282388631) (lf 12282388631)) (node (lf 9076798002144061472918) (lf 137998239645710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724918087124272316468) (lf 675621311187435540) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 819742003734659206) (lf 15033983072) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523358271) (lf 8855301941074556616748) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 138005084799024) (lf 1843423) (lf 1843423)) (node (lf 136905775554793) (lf 1098968476816900132) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100067236446342) (lf 139648580960286) (lf 100067236446342) (lf 100067236446342)) (node (lf 1646665) (lf 7896071254737473241142) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 17181139024) (lf 1892455) (lf 1892455)) (node (lf 141304358772929) (lf 140753058463792) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 3691421747) (lf 139652339056726) (lf 3691421747) (lf 3691421747)) (node (lf 1990867) (lf 137997836746760) (lf 1990867) (lf 1990867)) (node (lf 9298240007368016167084) (lf 7969732107153134878732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1215997190170861574) (lf 3457393) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1116998273120780468) (lf 9298239963929923944478) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709622509769) (lf 882790749182656534) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549813) (lf 8560172037099036901396) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269899) (lf 1144001175226966046) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 9371954890327439704108) (lf 17114325151) (lf 17114325151)) (node (lf 17248821471) (lf 12349300846) (lf 17248821471) (lf 17248821471)) (node (lf 141303956054201) (lf 8707745998485074772004) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15637749925) (lf 105564659515436) (lf 15637749925) (lf 15637749925)) (node (lf 57729259970569) (lf 9371954895824997842998) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 1130537662727225452) (lf 66528037642313) (lf 66528037642313)) (node (lf 3187075) (lf 127555697705040) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 4764852231) (lf 4764852231)) (node (lf 101716973740197) (lf 6715389548831227346974) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832672917) (lf 1130484879725854732) (lf 14832672917) (lf 14832672917)) (node (lf 62129856913489) (lf 1044912086343876620) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155209) (lf 3391869) (lf 1155209) (lf 1155209)) (node (lf 1548467) (lf 8264961092519480180776) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 90170356006948) (lf 1810643) (lf 1810643)) (node (lf 140204444672243) (lf 101165136478230) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 303139) (lf 963880277192015939) (lf 303139) (lf 303139)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 107762542297156) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347548) (lf 8560262117887677497380) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15772016811) (lf 131953073193006) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 9150666030031676768320) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789388457) (lf 1153003977105915912) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326217) (lf 891820483728162884) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152082650513412) (lf 3211609) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002839869819446395028) (lf 7084369466302363254814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 1130531059214909452) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17181843688) (lf 9002749776382260445198) (lf 17181843688) (lf 17181843688))) (node (node (lf 12147925125) (lf 11543273516) (lf 12147925125) (lf 12147925125)) (node (lf 4362575925) (lf 9298167911833444024360) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 16845832240) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363734) (lf 8560262110191096102934) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 99517413499013) (lf 1144031961552699459) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543813) (lf 8265006135112823734324) (lf 15369543813) (lf 15369543813)) (node (lf 7315693637) (lf 108862053924934) (lf 7315693637) (lf 7315693637)) (node (lf 141304358953183) (lf 17181376560) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 103915460010125) (lf 112162400469046) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 9298167931624653324364) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 101164197462024) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 1062958370958999622) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 8707908156658962727000) (lf 1204363)) (node (lf 62125695688749) (lf 138551887888456) (lf 62125695688749) (lf 62125695688749)) (node (lf 122059348295822) (lf 698136016694919176) (lf 122059348295822) (lf 122059348295822)) (node (lf 130307900154029) (lf 9076861008551869251592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797121270128132100) (lf 3342697) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16577388695) (lf 9150503881753393463326) (lf 16577388695) (lf 16577388695)) (node (lf 6510288983) (lf 85222083657748) (lf 6510288983) (lf 6510288983)) (node (lf 136905641320629) (lf 828752501322055700) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963870386419851398) (lf 16644595832) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228243487) (lf 8855337969871575646252) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 107764488822852) (lf 14967038111) (lf 14967038111)) (node (lf 141303956299961) (lf 891813892295540772) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 126456052433030) (lf 105564391079976) (lf 126456052433030) (lf 126456052433030)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1062968269717995608) (lf 7986864231) (lf 7986864231)) (node (lf 141304224686305) (lf 17180770352) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 16308936883) (lf 139653010145376) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 1130531058946473992) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007367613317292) (lf 101164465389580) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745222791) (lf 3277173) (lf 11745222791) (lf 11745222791)) (node (lf 516157) (lf 9372080983420424912926) (lf 516157) (lf 516157)) (node (lf 16711950553) (lf 1062934734277804054) (lf 16711950553) (lf 16711950553)) (node (lf 69827109511283) (lf 140747421122580) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10551960982613777399830) (lf 963862685005930536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 8264952088618760306734) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821465) (lf 17181376667) (lf 17248821465) (lf 17248821465)) (node (lf 9445854497302812229816) (lf 891802891542118436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101716168319113) (lf 123156845821996) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 7527172407557188288576) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487820872) (lf 134150821412974) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3318163) (lf 1044953873154637912) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3490125) (lf 1122439) (lf 1122439)) (node (lf 134702322573461) (lf 8264916051025648255006) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269854691476) (lf 85221546786828) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129722695729) (lf 8707836057283482812428) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3422740499) (lf 3506557) (lf 3422740499) (lf 3422740499)) (node (lf 1564851) (lf 8855301938875533361192) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 1044925283906158628) (lf 1827027) (lf 1827027)) (node (lf 140204444672215) (lf 101165136740374) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29140078370853) (lf 1117002671837872200) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 8855446057362144362542) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1107993270875504708) (lf 1990887) (lf 1990887)) (node (lf 141304224719085) (lf 9076861023945032040484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 26941055131685) (lf 100067638165556) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296242312) (lf 9298077857433082495048) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905372803273) (lf 1153011673687425032) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211535) (lf 972885277557784644) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13490004101) (lf 3318163) (lf 13490004101) (lf 13490004101)) (node (lf 65424633258007) (lf 8855256897381701435422) (lf 65424633258007) (lf 65424633258007)) (node (lf 122610110881991) (lf 137998105427980) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 972855590743572494) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659603) (lf 12080021539) (lf 5838659603) (lf 5838659603)) (node (lf 8389107765) (lf 8264925065921484406828) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 138001997414448) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957162926262) (lf 9076861016248450646038) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1026919682631073957) (lf 94568603549726) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12027664485213765386246) (lf 9298059832039456702516) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6778560549) (lf 140750776918086) (lf 6778560549) (lf 6778560549)) (node (lf 9445881521099733975230) (lf 108857020432432) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 846771849111306380) (lf 136351656640566) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 9298276018015710412876) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712141) (lf 7969876220142187741192) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309861) (lf 972886378545872966) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1409359877) (lf 3506487) (lf 1062977062791118952) (lf 1409359877)) (node (lf 35737416605737) (lf 131955086458956) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 85221278351368) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091597) (lf 1152999579327774732) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758472325) (lf 3309933) (lf 13758472325) (lf 13758472325)) (node (lf 136901614297269) (lf 9150548917749667250206) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769417) (lf 1044920335634071572) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104933028069) (lf 8560027921910960783380) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5972877321) (lf 17047249022) (lf 5972877321) (lf 5972877321)) (node (lf 12953575599) (lf 8265060173910305767468) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 12349300816) (lf 1843297) (lf 1843297)) (node (lf 141303956283625) (lf 1062950678135930916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57727112224777) (lf 123156577386536) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 8855355989767643299894) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 140751984877656) (lf 15638257863) (lf 15638257863)) (node (lf 141303956119745) (lf 1044942878038360132) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 138555109113976) (lf 1482805) (lf 1482805)) (node (lf 16443400389) (lf 137997836992520) (lf 16443400389) (lf 16443400389)) (node (lf 69826572574767) (lf 140746883989516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433743) (lf 3277175) (lf 1433743) (lf 1433743)) (node (lf 1007677) (lf 7895981175048344272936) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 90170355744804) (lf 761939) (lf 761939)) (node (lf 66528440279127) (lf 738672805482364950) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 12819095703) (lf 1135014320024813612) (lf 12819095703) (lf 12819095703)) (node (lf 17248559295) (lf 9150404811357684154414) (lf 17248559295) (lf 17248559295)) (node (lf 942181) (lf 107762542051396) (lf 942181) (lf 942181)) (node (lf 1024123) (lf 1153030367264423972) (lf 1024123) (lf 1024123))) (node (node (lf 1044936279962452104) (lf 139649520484396) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 110514274869385) (lf 7896125303430559924288) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487591464) (lf 666607514862911496) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3449251) (lf 140753059119208) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3293521) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 7379481342685233922078) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1130511268005314572) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 6051207674188580175886) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 1466539) (lf 8855337967672552390696) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 90170356252708) (lf 1728715) (lf 1728715)) (node (lf 136905775308983) (lf 140749837615126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88255274414891845003001860) (lf 1080976068271767619) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 9150666020136072118318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 108862053679174) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345000124) (lf 108863999754288) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 59926403915789) (lf 117659824472116) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 9150666034429723279432) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063176) (lf 972852292208689160) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375385) (lf 8560262135479863541828) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (node (lf 1396180759362289686) (lf 7379562407478526738462) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 118211661586583) (lf 1130538755796418572) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 1153030365788028942) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 13422362691) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980123837) (lf 7527082324569524437036) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 138003205521456) (lf 1826911) (lf 1826911)) (node (lf 66528440295513) (lf 101166076002340) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282355881) (lf 105563719991326) (lf 12282355881) (lf 12282355881)) (node (lf 15503794375) (lf 9150503893848021368884) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 127553751547984) (lf 15638241445) (lf 15638241445)) (node (lf 141304359002353) (lf 127550328799280) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8707709974640019669132) (lf 112163071557696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 9298276023513268551766) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930605) (lf 7969885227341442498568) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375405) (lf 1153051260267364422) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p35765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211c465883b2312462e08f8f40a3130d2c8b4811b22da3a728c3c017014545fe2bc917ea30b0ef42ef5183851606528b0c7311e31190e7a185a10c863c6439890ad22c23d02321cf430b42190c8c0c5791e3245fe0d9917d8bc245ee3328f4ca2cb1bd414b8ec68c873d0c8b28642a2f30d248ba5177890613a28bac02306c145967a2916522c73d042cf9162a2e71cb47a65171839e0baa87ad0f5107545ae011848ea2cb167c1a983c1071a11f4763804922d61f3c41488ab0b3e0d4c1e0838d08f63d2c8b28f190e6206cc57051658df23c640d981930bce080c3238f470bd6165c32246439e8a3d0c79b91650c863d0a8b7c5a12159190e8b486431e96166c877516d88920d847944643809645a403787cf105222ac42787190c860a2c78c46438b42065c1018f050c8616647a3464386960dec22f86f30eca3d1c2f5864d0c8545a6011801f22d145ae037811b004645a674e916788923ca28b2cf410b42458e78c90ad22c3047c763515f8696166c230837aa2bb10b4248515b823a3a728acc5370975453e8a784baa2af048474e5155a0ca211a8a0c8cb2281454e3978f4ca2a313641ff510ba21620e28a7c5371e9911d623c847509d145368a485bca2970de48a4d0e1111d123e1a4857306c10dde1a58376891b123426b848ea28f10b42455145817e39a28a1c6770b0e15828a0c83b06c144fe010801d1c5944f62cd846706f544ee01b8017010a0944175513990ee1f3289bc05500f944d62d18059071944ce2bd87250bc91c9e2bd87270bc944c60268081001144be019805900f91f6645e87d8a25b11f41c6512b801a002c087512980160442388c6770e221bd2139c16901de09be13982cf04dd449e09487410a060c6c3b5902f026d4496289837d090d418e0329062a24714643b95121865a41ba08bc4d3099a0ca43bb4113822e004c089511f8db242a288ec03902e9430e1868505218518de1ee840e8c67036c078454f8c6e153c319511b91aa20164588804a23316542de51178b1605f288ac44109d1444e33b86b2a223161c359510f864e0cac0cb503b81b60442105c20b0e8240ea886c829112d442e464884506f105760a7802503be057237bc7470e8a1e92379c6f30aae1bda7c1cf811f0619247bf51098b4a065a883c31f20e9209e47382cb106e209a882c27d2207238440ec8c71039440637886ef052e122287fc42f0cfd22d646588b484a3094407850fd83920062877c04b21dd43de0a785750042012c87b437986960de245bc8a7116d43ee11982eaa1f3015c0c950f782ba1fce03787f321eb232c3e450f39126203645e880c90bf21dc42f50f1a1c22162877c34b06f201bc42290ed91921f1a875c3b5073630aa33dc5610e9219ec27450e9878e177a873c14f20be0582467c30b06691ef646787bd10f61492462c8d30e0e1efe3df88c4a1cb0bcc3a8435f86920d7a871c34b06e943864648844a1bf13542738400a1bb053c0ae47518e7e1d423a7c73f0e9d436e39f82f70ea119e63a48678a1b30d242b483a706bd435e3e987f48cf319e427450d58ad20eac2de50d38d5e1d7a868c51d065e1de2861d0c30a49433e27c8365080143363a385150dd61dda865c129062603e409b509b8616426a864c6ab0d3215823b3c7410d761d9a863c2f90c0e1d52862c52721870ce4860c881110620ca85fc5110e8e1e3c85ec3230ef142ee23690b990d21fa23b0c4fd0ec142de3a2875f0ec219dc2c08560a16b00cc2c48261036e05ea859c5270eda42c646d88788fc7231c3f150af865a1dea856c28903660652855c56b02b942a61948774a14f11ec1c650a5887e113427450a38af61782850c23b05d5427e27c8402a13b1aa439c509b85e60ce284cc0db02291dee3a3877aa12f0d440208018991f10b427448b989f213a2450c8c911411ede3db88b8991b323c64684e8a12b162c0208370a12721dc420509191961fca847c23f055d1fe606e82ea8f771eec3fc408f825e023a846d05b06c121c64538870a11713d4844c3dd080141de00b81188fcb41dc3f25087a0fa0baa3e2c7e50f8a21e429350858b0a18c2841ced3068a3b3a840c747032e16943bd507f8b4a065283ec0e1021d41ee06d810ea0f3031c108507791ba21e283ac1c7042141ce27c8454a0e34184293506f8e8e14643bc506d8b4e065a835c83d0fa722f43e950698f061e245fb489d917a2272833c7450ec14196465883aa0c7169c0ca486591ba2192400c8d11001418681a887a90d7220c43548698f7e21a282fc84110ee1fda82ec2fd20a921be41d88cb10dd1dd63a38774a0b720ec4658890a0b31a1c17b87528bd316c40ab8f088bcf179c2a685e8915f0c6c53847c18f8222ba82bc8db119941560e381fca0a71d14182862b0ec541461848886a09f40fc19b504d82c60c040fb481791a2205a825c35506ae13a2824c24f2081411e2ff81e4a08b08cc820504385e6285a820c1c706020baa81fd035105940f63e2886508d9221e117827c906b0cf419d47c38f8620d23d7c7af110e152a81dc76d11c6202e458880a900f2374403503981b6006281bc42d08ad40d646888cea06720ac818c8dd0fc940be47287ed91061fb246dc8dd11b514ae19c833d91b62374415433b867a0adc19d45298a5612f4294502d86120cea815c5f305ca13a2814c3e30819) (ReplayFast.packedGroup 6 0x37540578f1922ae047c763806122590386231837a815f3d0405791531e3102be23c8f411baa001405783af1e52038423e91b481c33d04057838f229d02be23c8f411baa451474e80af08fa46ca057cdd51e8202bc23c91451d3a3c64886801f000a068408d8ec7229e03847a5806f1e8a1f3a070c0630b46468c14683410562045438880e104e13d1641488971e89452e1318345056945167a08479228a3752896c0db051204527a2c00503423d12886c0491d8e43b61449062907715a42c886510b7511e67a08dd5000a068479b83a308f23c6438e87291e963d2441d85670df6446241dc04b000a0e8c2ca914a88f33cdc6ea804b000a0e8c2ca834b015e068478c847908be0dec4268877102220ec763806105120acc0c7833104063d1c328822890773cdc6ea804b08f2046c74e84ab107542b62d2918288f33c6479b8dd5215a11e476350ad9baa00142d4811b1d3a44348a744758bde13a2057c0050b5206fc8a980050b5206fc6ea81a1225a3b1c030828908ea0d4c2d3847d20da0e340898203018e0e3c1dd81311cd23ca40238023015e01bc87687d488eb00142d481bf225a3b1c6ea8f3708ea12ac23cc04b000a0e8c1448061022a036c74e91730f9e20a442786431e8d11d60258005074616541a5828900c2459c22f837b108a23243e391731d3a036c23c804b19a2333c2228475209642b400d913f010e00628b9c04b000a0e8c0d0801f00dd459e25d915b828e044a896cdd502363a748a2912c8f9b225443b87cd00dd451603285a722b60e3c00281a11e8e16443289144a2b70d4c00281a1071a11ec7a585931e8e19442249145075e3ca28a2c0050892465479485bb211b0d24011908ca25b375408d8e9d009200142d4883b221b11241e9483ba29e44340028f370b2a0d2c1d1883aa21b008c8b350ad800a16541a583a3229e20ee22f883b06f53d1600283bb1e5215a41c785930b763d0e3288f4691131f3c88685ba8a83018c896443d887a13a2205c40b09d111761a98063090a0e32003c6450a96228c4658888800b3c647a1845d0b3e15041c781b300ca42b476391451baa00143988f4100fa00c48ad4005a28a375478c8f4308ba167c2a0838f03661c9c7a48065032a0a2c7a586730326080c8c885e70bca45fc79486470af20d247a38f450b2e17ac32288a31156232c41488890fba152c0028006a28b3c647a1917308ba01947a1859f1e3242b476380490a820e3c0d987271e9206541458f4b0ce6064c10191930bce17948bf8f290c8e15e41a48f47228a3d128b0c4f908ad457e32285450d9942ce28190b288bb11748dc915f1e6e15047a183a122c23d028afc45d22be46e602b8dd4a2bf3d0c2d08f370a820e5c7948f430afa0e3c8af85e49137232c44d445d9e6e15041c78f4308ba3c6439891b8a3770f742744415806a06d403e44118822136420a445d9e6e117478c51b99e820e841c98dd51e5206f401a807ca36f02b48d7c8c90fa911761a58541071e3d0c78291b7037a46c403e8e9d006a00bc7948e2d0b421172420c1dd0ade0fbc8cf445d8a820e3c7a185e70c8e17942b185791e8a07741f791af108221dc44f845ca36f3d0c2d08dd51e8615041c783971e5215f40d985e4a36b112474e91b382363b1a8d8c03100f946be2be8f290ac600ac1b151ad827a04428d5c0bf0325208646e88210595101e27c8406a2d30e3c03e45418a8201948b451858b3e46128b4c54100ae45a42a0518b8a1e14e28b6c6770ddd45a66ea80611d8e462c0308ec71e6e01148b4811b1d3a0d2c7a386431077211c465883b232a45b28c6c53b06f115062a08dd51e8646ac8c6859f078a3c640de91930bce179479486470ac615e41a48f4500fa006c0178e2d07de0d844208877113e11740ee8f0488bb18242f58f4688b31164267845ca3573cdc2a08dd51e863c648d5916f1d8d46ae0de80cf1c5a0334734808100a20d2c2d0819503260a2c1018f4b227a46a605687d91091469e26f84d9090d46960668e68a32316840da83cb232145fe2cf81b323263ca42b7917f1e89466e1a8803b23354656224844b232a3ca28d1c28d056546861ee8412a33f17ac304512d8b3e0d4c1e0912c850b0a14175519d8a6e0f428cdc3fd06e10fee1fd83f709d146162be9184a333144c27451978a5a12ea8bdc34906c1429e1a9859d0782429a321c59906f115067a18643231a15040cc85630b4217842f28f19215a3b1c8cb8f290ade45ec7a25197878e462a2a0d18d0a8146562b98f48a30314643bd429185220a5417545418b4246042a051658a7643ba2a0cf450ade3ca42a0919322bf06cc78c45419e6e16840258f450ade3ca42b68f49088e3d048b187cf1052213c8af8f4b0cee15028b1c06f023e048400d8f191d8e3a7413186328a83150429d87cf1052213c1bd845f08c64592321cf4322c6190a8bec3bd0bc5458e8c691630b4245f28c7c8cb1112152a8bec579033245f28b1d18d22c51ede3db8840a313232445d5163a312463c8b151938b3e0ef48c8c57d0bc9463e8c4859f06a63d140cc83c1071a17942f3913308fa11ec2be8f491d8e3d2c794867300920d240c9864704063d1c8a2c5eb0b2e191445188ab119620a444487dd0a96001e00380ad228946368b98f18a3133cdc0cc8f1900960d2c2d090ad032a3b1c1458f4b227a)) (q (ReplayFast.packedGroup 6 0xd401782030fb20134836919b0e6212ec2f385e50a3e191c2bc8f3f072238a4797808107da46aa829c057117e00148298035218e01f2004c009015946ae8d580aca36b00d4463c57d06e1170600285c1006a015c45f807d036a231a8d9c59d0e3617928d5c4270fba21828d2c56306e145261bc91490b7d466e78b83911e2946562ce870f22d946463438f228fb33b141c88ec280131f64004518da2aa0dea89ec4df0801442e01390590b2a442a765ce211d963b147618595009e009c885905891bb209441e45c191ba016445e913d1e560e9c7a745bf8b8214ec2df48d191a210928c1c059117945fe28e8142a2eb332c66684e8a2df0fac1af47d78fae1f64832884922cf46341af51598e4a116a8a9ce67072239928a6c83d104a109432d8e60a1a7434c2085143a0b643328a0cf1507d6389a829d0531e760e9c793513d87620e947965131a19a15a4015912391224406832917aa1ff196c73650e987ca104a869c055117d43464128428a19b15a42dd50c783623c741cd8f16a17b39ac1cd8e66a1571bec2dc50958b2a196c1bc90f1085141fe32d86531ea541b629b872b097541661f590d8a0a70e6c1c88f2c9cdb16542df888f112643844128379084a013c1f38e1b07d60fb47328e6d208f160c1b8502b89ae137c2074f4d87ca0062463c8c71e720e6c7a748dd91ba3ce41c88f2a91bb0e941cc8f269163133445848d19e06196c79d48c98a1e18da463c3b107323cea45fc5a7071922f62cf838c9163134420748a78b4a44021a0c3bf068122663a5902a911b0be4823488b80c2454a420c64d1081220e1a8914291030d2c89e425181ba094243bc14f215521d639f90c690e71d1486947678a0e1d9a431c57d21d104ce0948132827304a409c4161829e05820afc14f02bd0d6e1a4835a86bb0d241ae436386920d8a09dc129027504de0948136826b04a409a437b86960dea3b4c7410ed11dae3a0876a906f1cfc82c47538e7e1d4a3aac73f0ea91db63a0876c86c30eac1b047ef906e1fba42bc883110120a644188568f7320a43dc47dd90521f723e7c8290f9d1ed643b87b48fb721dc3ed47fd91621ff240cc8c710311fee46387fa9027234440947b391a21eca42ac8d110a917b646e85ec89972374265481b91ba206a118c8a70461217645388be904b22f442e47ad91921eb22f6c8990bd9152e446854a9047222c2a544cb90e6132a409c875099510ae431842a8597209416547b390460b2a118c813046100263d980088f5b1eb400447b58f6a00223dcc7b900113d2e2ad862e8c87013c3214f478e9243fa0aec57102b93d0e3a391228ec31d143b04f418e8e42f2072c12d01c919fe3a4867e8ee71d1c3b947778e8e1dda3bcc7470ef117ce3a585f28ebf1d143af475d8e8a1d723adc7450eb50e361a9838c828704ac0a147638e8a1d8a1b8c35106e13cde030907e9e531464857445d8b46117278cc06122dd3c1619490cc9d8f1d1c8684e9d80ca41b2734c351212938b627e9052800b00148b348cb803215640c943758b2a0d2c8a68374915710b42434005815e00143888f188f6346bc41c40b181620062388c1b121d9080624285a3051a1c42002c0051e3107ee0fd82d10401151e2688412868300d41a9858706e2113421f91ba800b02bc02b8ec7000a455c0d88f4b0b260d047a08f3722ce169c1e18193236201f410180bf1e0a3a7400d8035005e39a48ac80d51e5238b40408349015a1f5c3ee88cb10521ec445591310a8e19147a34f37815e06c402b8ec700a2013479b8e691177169c8d54341815e3b1c1a0804d23490d0605781b100ae3b1c8b3811d1d3a46c41c783bf06823c122a4c6490b6d0d060028f290ad20d248b380af1e3206c4831827506823d0476391571e96119437f8593019e38b406680271cd202047a680f51e86224444788cb11921ec445d80090a921b327a6c0af22ce016478c81b1019e38b40668e690102009c00285690692169c0c98203015245043eb4f49806a0efc03e41f583ea0baa44bc08101590d860158360868302bc8b38005226a3d2c78c83410df21bec7a68f49226a0f0c02c83530362169c1c6819308ee42bc29b8345056a1abc3d24341815e00148b391351e96164c1e180590362169c0c9807d040600bc05f8e2d1cd2020405687dd1052225c1a0513587860d4c23d9134a2e7160c8cd5045864a41127a1cf430b6d459e0579163819a10428a9c0db22a50d0600283410b6e3c148accf4300090d061a08004a2af015c0d890aca2a70a5c08a514f85060baa8a2c3dd080544fe01a83c9226d41fe14b907ea27745242dd512d89be124288ac513091544361458f458b4a0642055c0f5015537561ee840c99a31cbc8ac4361869215a41b040e186960382667c5a505161c42426c44f222921161a4856922811f561a4856922e90d062b38f490ad2111c79440af815e3c1212dc061052e442209fc59506f102be78c8dd5015e0d0422f88451e6e0d4c00283b7034233446678065023e3b1c24282891e9641b42c986ff0406048474e80db20f604c409f813d1cd2011c3ea806f003644fc00c913b04b618ca3eac0050f9e1f1c41488c9112e1f5486a80a91e5201fc01f8018908b00141db81a106961654025837b109a211443b88c9112a1f1c7a291631e913d162b38701223111e606080188683) (q (ReplayFast.packedGroup 6 0x3cbe225902689070f3401981bb226d0d062c4817a85073f14241901d06823d5c141825f0e223cba3d8c22721e616fa141c48322d20efc7f483411eae4534019817b0a9a05d4808915500b236cc6d88fc50e22418c0c988bb1dee0a0c1438203038e3a3402682eb03de1ec472e5169890601648a683411eae459e019807ca2bf0c0482a5155a29a120c02c83411eae00cc8b4514d86823d5c0db8fc489070d047ab81ad09060d047ab8f2780662afe02b807c91a315fc0bc44839ffa0e3c7c980cd1d1a033c72e808111a24092231d091112216ea1a0c0cd20223e4c2318ef721fe3a347938155203a2afc0678e5d03f607641a08ffd073245341e58482a29b3e4c87f8055006a01f40da8483892e128c810856b06e90d0680e8055006a36cc6d883bf00fa128424b84a316262c642418711036a0d0439c4abf957e013c8aa4abf957e457c8a69020a2bf40747c983b1212a45567fe87111f8945368da84f907ba033c201514b885a4662231c0cf08c52afe7c9838f077e0f2c7fe90952041118e79381551f2639740fd81d9157e40442318059006a3f148a1c1b100f9118e079901d1ffa1234231839916252afe7c98e5d03b205540fd80f31e4e40741df83cb00f63ff4246902108c6067455f514189f24512793cfe9005a15dc80e8f93019a033c74690111cba0e940ec83eb01023c9a7adc1d91eb543fe0ce902120ff3c647e24f5d88c60e641bd4f5b8aee437482f917a9e5f3cbc77b4f538b4215fc79cc195032605ec82281789e63162c0bd4f2f823a3af2796c2d903f93c862c581789e2f00cc0ba4f158a264682764c4491fd13b1628984869d8700b48bd4e6ba1120f74266840c909316541cd837910924384412888f1e5d399606d80b1207538d68a190589c370c9c14c443d888a10f2070c05101c102a6098814c812b104404a80a9071e00141e283bf1cd639940678e1b07d6453482c4e33894610a204ac0a9012a0f142084e3183da17c479a4e29863a0d1a710c525102621ea46ec42510b6216483290e122cd1ec6040802707d61ec229ec53d21fd23460278643040a46a204ac09506e61042440c65b0c9e3c323edc23304d111962d28192812b02a41c78005012a124c1e188811e72033c715905907d620f441288d0812b10440548077000a02540d88057019e169c8768193040638c402b85a70362064c831828704ea43b405483bf06a60014067838f1d8a41fc101800500ae033c8aa846511ba3cb2232c1b1019e455c23286f90dfe1c047ae914b1eb511963ed8e290ad23c84448888f20ca22848c490591c4238d471984650b26457a718c8811e7238bc764808120b201348db883899a308ec7a340959e2e334402b85a70326080c05483bf071e001406780951e5a3c2446ece31004e0fac7a9907f084a216c42c906511420d7c29e853b0c890256054838f000a025432d8f15228223747134e299d8638a40268896812b3c04712808120b2009c1f580949153073c2b047dba35e1f6c44788a91e61455610882df039a0064072915389ae137c209513ba21e3d62885c4dd09ce103a87fc2050c8943662aa862c9eb3146c0a14f3b8b22216441288a11126191429e85b69e6b02140e94f319e6215a4790c5b70b22164c79091571eb13cc679885910c8a14f42db86ff1e2a455c79a4f39a1b23cec1e68f38a1b30f0c1e28f4ea1a71bfc868ceff22ae3c42863d05907d63a5a82dc36120b616da765c4a31d9541ae35484529e67033c71248dd884a237482c4f27812e41ac1af4ecb892e2ff2762cf011c4a0fac04080271e12416404ac83d0fa6025274fc1311d37147c0a64e9987d2436274bc8dd0849220674b83c311013a5e79c83bf1e5539c627c8e6f87ba0ffa736c32905d5399e27b875a916322c48c54e638aca19542db4e5f84c6114a668c07b01512b762798454926713cc274488187923c9a422c3790c9e44ea3ebc4f9211110561ee90ce81530014869841500ae22fc0548e5f1cce01443eb807d003600d401780311cca386c1f589331cd6168442291331cc639bc8ab85731ce20d8c8aa88809267014488547d78362398a054c00521a6105402b88bf015206d403e801b006a00bc2d0819304061f5c018884520da24cc39885e7129b17942bc866c9267013410180051e2a389c8a080810f6302b43d8835c908b16840da88450e4e1162422ce97023a3c6a3ebcec51d863884027808107d61f5c05640a980ae22fc20a90d3000a3b2c0268add00fa006c01a802f006202a4499894d108a33447aa85950cb60de442490e1104a223c214851f09761be439485b70ace15a479948459cda21147a7811d1d3d21162ca8379108a211a736ce99023a3caa4a6cf1d1c4e442c78a49339e123c048858e248153013479d8f271c563a6c1a4905907d6020406a8839107a46bc3d687d3129a24cc04b80fb0152084c7814add800a434c20a8ecb009a015c45f819903623c5c77f8075019e39b478e85950cb643fc1bc86f915b939b678e8f1b0b2a196c1bc8e6d1092128c86850bd81da039282cc02720b13b2e02b88bf217a01f401a802f1d9542f60d88ec0a0a7416c1ad4f2f884a16ec1f391a495bb12ec424851f21a1291e56e80fb148d1f6628d85c1864e050a20ac0050b82015c45f9153082a42f22e0c5c121a6001402b88bf20a606d42d0807d0326) (ReplayFast.packedGroup 6 0xa24030907aa3971c1c8e5876aa45f0294108522d857209e2915cf131f2a48a62c28176a44f1b643bb52258442055c0f082c70491488e31f8768a4431174208521f82ee16242c28762a43b17d490e51a58a06469290ec1c3042e079243ac4f110e9486e05f8412a4331e4c90bc6a30ebd48561f280b5011d484e37186e9242318743088560a3df141c8f7520f861e1daa906c86b08d947c618291f0a40302749005209838e02fc904520b838e48261968210a40f058c13452058b42177a901c63f0ed9480604c8018a3ff08cc13651fd89b2100a8fdc50b235147e619a91f7a07e1d52414c82907e1440e13e91030ed547d640e87e8a3e313dc8f851f391b61db28f8c79723c147be35d876aa3db058c8f5875703f147ae0b1826aa3d310b424451e7a20609ea8f2c3870ac1478e02e8018a3c3188483351df91ae215c29051dd8c4602840fe51dba236078252fc3190636297a8ecc31b0ed640bc09c51d7a06a20da8eac2df03f1474e2168452a3a30b640fc51cf8c0e28ea8e6c70723971efc47051c9863e084221dc43b09d146e6365876aa36f03f413e51a9862a469635e876aa33708bc41051838b420642435c86b11c920a641488d6a2fb16240bb5155839618b28a6c45708a644fe01f9046a1e700f40ba507f81e61ad414c50398afe05da813c17702ea15340058192a04b15dc87950218afe40760198178a0230f148c14ffd8afa45f27f4c05b20713f1606f80189f271fcc8794f5780421fcc4504f2f8a221dda77bc03d23953b0e2bb8ec29d1b00e40684e5d8b16010479c4e1780c20a240ca4db3807a1624133817a914315ac879453d8ad20fde03791010f910a0e406822684bf16541d180210ad62122056c1d305d501fe812913f00fe408429e825f1eae02b42b5859107ed02b64508ef70a7a02b472e902500fe40842c8913f0506385c44a91391b6536c62b585910ca2118c879425f80fe4084812825f1d1a44e444a853d204a01fc8108591227e43342dd8fe90ac6159c02090271b623f1275ec1ab21d93a364508ef70a7a02b472e902500fe40842c8913f0506385c6d9cdb3008a011c0258e8d1ffa40443278e351fd23b2480e813d1d793b2623e83bb117d3af61418e1702423af47e2828920f536ce29e82831c2e02b472e801d227e01ba450c53d0506385c0568e5d003a44fc024806f1f8a22847ab807f20421f2483280ad1cba404482c8fe900820a0c70b9025227e14f402488890ace409c2b18db184c206ac0bd48a18506385c024853d015a3974812807f204244fc2b59011111300742c8864f10932224037453d80fe4084141853d1c2d211623b847309d102b603f90210506385c056853d876a40421fbc5bb04bf193c80840ad815a44fc1418e1701963a34023806f01963a34812807f2042164489f87c72272228444a8f930ca214f42dd40ada02201fc810801b0506385c0108f5700463fa400f8ebd08a2409c2b380ad1ffa40942c8913f0c9e16ec4498825084a0f9c73483bb203a047c77b8fc501b6097c07840ada04a01fc8108591227e0a0c70b8373009643bc00d8023003e3fa475e90110c9e02b442485671e5e0f52056c591108901fe1418e17015a3ff48a683f71fd240940568ffd0b320a0c70b807f227e36cc6d8805d0f963d5c01090ee8f9701047a943f7a04a02b47fe85990506385c89f802321dd02b61418e17015a012483f8ef6815b46dc03f901100be0a0c70b8db31b621f2c0568021004600747ab8fe91cba0ef473488bd089e0fdc8a547cb8506385c1d983a91d924072056cf93204a4044329913f0506385c03787c90f9641944129155015a39728aad155007a00fc7ab916f1fd145568aa84249ea706bc7a9515587ce0fac7f490ff8afa4622205c409081502b6065807f9f2644fc81282831c2e3a3402382051f8a47348aa90e1235e16840d980ad00fe020472e91c91ffa01948318193050e08440e390ff006e028c1f390110ca646e40378425104a1f2a87fcfc50506385c78c90fea2ab3f148e682831c2e011c89f87c700de0a0c70b91551ffa46a475e919b1fd211248d2901ca3370a0c8cd8e16a39b0a0c70b801b0042007c7ab8ebd239706e42bf825f02f547268aa8642a38f15ec38f85dea38b15dc1af516f8aee45ba8e1c599003a43ba8e0c23320f946fe1ef85f2a37b08cc14c51b98506385c1c783a9073a0ecc7f48ffd203a464c03284ad117946de8d48ebca3331664877513fa27e466481082831c2e3e4c0cd8fc51eae3c6401e90ffa1fe3bda8d5c59f0e620f042f251a98506385c08d81211dee150480e51a5876640428cdc3a9202146661418e1703423e4a8c4c3bd06e145a62d38192a27f0a0c70b913f1eae066c7c951558506385c8a6c39d202144fe7e281990506385c7c981a1204215fc78c817b1dee097c87fc11b1d790a0e067914d05051f4632d839b0b750a0e80882830fa2237601a83c9157d1f4672e90ff1dee3fa41a4802707d623740668e8d0102013402b90ff1dee39747c991b100fa3af401980d51eae053c0ec87ad0fa2025a46ec2831f260e3c1e183cd1ffa4084028865b11b943fe72e82831f26453489f8fe921fe0e3c1e6901120420fac82c865b1d2d43fe72e8283229a44fc7f48f93226e00cc7ab81fb21fe076480883eb080e2af28a6c1b11f8943ce01281d921b9)))) (q (q (ReplayFast.packedGroup 6 0x9b2944ca0d007a325c0198c1f025a04ac08d8cab19da44ac088829b095e0532873c38f075a44cc67e4dad89aa139c1ac8405014e315c68283ef05a60b940fe89b29997439c1af40a7814e4a446658c3900660b4c17281fd2562352c638928f1b061354273840507d626ca665c0a705a60b940fe92912562352c638801b001e4ad466d803d1996368c0d083af1b5619442c88e351b0534ae0d092969997352c95a8cdb19964acc6d64ccb8afe139c17281991a56168466585f30ac136b66a592b519b615fc65092b70f9241942478dad035e4a2469552b78242046c0378d97196e012c2a08d6aa56b066c81287f721264acc8b78d82a5670ea46c152b1806a00fc61c8ca1023632dc095912b051234aa957c035255b00c422a52ab8102025a954c44704e14a9e2bd87250bbd3a5e74b835e9093012c32b856503420e8c2ca8848a54304846bd50f586be43d4037529380ce0342665c2e109c642b46654d4f913e424c1af4ccba51219fa053c2e505b6496c0534ca9995e345c649c2892255323601f8af5992604b4095811b1583330c65488898512043a053c88915ea353c9498c8d18360b4c17281fd2522029c326928f00362b046658197254206cc66152a58a0a0aea950c01b183606fc66b828919520124950806f075e046c663803f19254a862b2864d0bd61f2444d860907da0012665c58f0b4e16846658cd7009615941d18848a527306c0cc81a10326168466b4d4f95ea353c0cc819b033a064c2d08c349a9f323416982e503fa4a4444480a70bd64a3c326857102ba1fd444e860907da4a3c16982e503fa139c26e840d0b4e064c4dc866b0366347a646caf505a60b940fe92911112029c326928f18a6304c0cd8c8d0c9a314c2b8801b0336437484888911a9e31b40d98c589a9f16442dd83af07460edc62e8c6118d200fc7648c4d02363142646c2d305ca07f4560d2a115812bd616982e503fa4a4444480a7251e2bd46298c8d033206749468c6c991b15c401a864d0bd6006c6a790dc95eb13542739291006a101416982e503fa2224053864d0bd64a3c57a8c8d0ae205746a7c7f5113a4a643044c8d806a331c1f7807515792bd601a864d03322bd49528cc695eb066401a819d13660fbc9468d46814f4a3c27384d518ea337c57a80a7187a00d42028d4f07de2af40ce9292814f2bd463a801b09ce13540cd815d0fea1f4c0538ca3007e10146a783ef1579029e63a84e709aa029a57ac57118ea006c27384d5033205743fa87f70fa6424c9538035007e30f465180a78806361c1f684e7025a137426a84e302562bd45298097014e3234090811b1b3232e4206847d23594a9e63a801b1a9e0fbc1b1488985a60b940fe84e7025a13540979097080a22246a78c7507de07744d952939b4e4a362d0819291131354273812f025a425c202929100660b4c17281fd0c9a4a4c4448c130326163c2d08c6d03424a32444c64d03ba2224952c3ef16424a860c985a10cd5222661381930b4e168469d8d4700960e8c2b281a1111234fa949c01b25264a84097812d212e06ac68b52a187de15bc420889f2537424c1b15293833219340d78c6d0b224a32947d293251e31c2949c1d903ba336a948c2d305ca07f427384d52522341462b9293080632fc0ef929b07da33e2949cc571a0a0b4c17281fd09ce04b426a812f212e4a8400c840519e206641a983ef0ade009c67a92a512960d7c03d8843183e1f3c94952a5872a0e5c68081bb183d4a4616982e503fa4a42951c353081d4a86096812f02f24a7e2a98018a53b0c3419b529b825a04bc49d8018a5334a641f683e918b94a6663283ef1a7d4a561cb90eea523139c09684d5025e00641a883530aa610149488c711a9635ac013929519b605e40cc81ad035e30e46d183af252f1654877529586a2352c0ec893b07d6360a949c04b00dd4a4626a84e706a21014949929088c706742318876a52713542738351080a076c49d929318ba0fa4632529386a24a4a948c55306a60d4494881dd12764a4e1f783ed1a7d4a4662e8c6118a615bc0bc8199035a06bc6098c6d00460ebc32b8595224616ea947c1db18a54a36097812d212e3174019803d182631341d79130a51703ec09a487389f60c0c4394e5d8b4e019472e528984c205da30dc60f0c361582943c5830b02114a942c4ef209e1d52941c37d018e1042940c30904f20cdc93fc81d105d49f607786a908b149ee0818109003149e60e68210a4ef18643068560a4eb1a6c3568560a4e7140c8d290b10a492f2628085031791469618a91a4a4e31f94294526f89be136424542bb8272079e3f2852483c7079c15d81e2a4db40c418d8139014a105a896c513225a105a935c42d0a260df4255912509121ad40799126a4d33f6470383971fd9499e1c883a91bc949961d483a71c29498e7ee8dfb076a3f9a930c0b90712104292fc32d24bb1b5c28a8776a4b702fc10852598f0a1b5c7a1525780be0e3292ac32d0ef1489635e8b8c90331a1c17c85ff0ea2234c46a8819100a4892929c33d0ed549462778836a49f10d4072524d871218da925c2ff20cd492602e818ea48f070c1045245a0c61042921c63f24830c6c285876ca47f08bc13c523d8b621c2a91dc2f502ae093291cc3e5011d48de2c28178a46b13c43aa523384c61aca2f4c2210bd1075e0eb8246a463) (ReplayFast.packedGroup 6 0x196c60c453d80f21f540d0812d025e007462090970d16311432d8d5f1a7e012c29e468b89ce1354097812d1882425c20080790faa31340db85a918a2196c3458d4307ae0fac5e9468b80f206dc3ea8c4118a2196c3454c51825e04b484b8d7b1b0e34fc3288c52988301e43ea81b71882318462b8c5118b9315e03c87d5188231841a981a1025a04bc002865b19be164471a8cc7191a0062626c0790faa06840db8647189a007462b8c45252e31860d084e709ba135427191751b6235ba622c01d034216a4273812d09aa04bc84b840107a6311494b8d3a988b00746308d5f0b2a012c6224c6187d6283262bc7d500f206dc626812d09aa138c097835318ae31746699097003200f422a4c5d834236c46cc4c5780f206dc3ea8c4d0b5204ac628866f18ae14dc0a683451985315e03c87d5036e3134323868b86a604b40979097003200f46298c9b0d16046c6574c5386a6068462b889120ca314c82c811b0d1632c262bc83b218e361a629c12d025e425c00c803d193a416464d4c5183423d5c6d880490d1632e2626c647034231a460ccc19189a314c2b5802118a244e444a85bb0b2231d2628c06f00923142626c1a118320d4c096812f003200f4626811b18a31a2c6284c19825a04bc6308c190b2a012c84b8c5d004631163e690cc988300746954c1998a6318412fc04b04bd1f5661e80790ca21f546138c13218e30b2560c4e709ba1032444c19d11411f566098079025a04bc3ea45ab88f6333a0dbc079025a04bc0db85ab1826309c3ead097183606746d88c3c8b5701e40d085ab0faa317444485bf0cb634fa444c01d0342224444a9091227222840378cc7023e012c68b8caf1d7a34ea3eac079034204b409790970faa314c2b5802111122244848815f047e047c0908c51189a24d601f8632911316fc32d8c648fab1f54097812d212e04b4095811f15811f560d088a11b62424444888890b7d16ae03c81a10926029c096812f0df21c0437f85ab212e24d43ea8c7919c636c46db4935834231f46728db11b711f5622889350faa34da49ac4510cee04bc09690970b060b4c17087570d6609a43eac12d0256047c0908c91051a043a2d5c4d509c6345c6a98d5b0faa355a0dbc49300f2029c1ac81b70df21c0437f8935034216aa49ac4d509c6308c6208c49188a1f562c086770eae48cc22a45ab80f21f548328891107616ac44490cc8b5701e40db87d520ca224441d883d104a16ac7198d8686f7012c1bd41b7836e06843ea9065112216fc41d88898cb6361a0dbc5691826308c01381b70332067460d888906c2123c60c8db3188122268568c450b26419444888890b6d06de49a858f0b26311414590ad032e06ac1018c1b03b222843d887f7212606da49ac0270ad2448c2de48898cb630b20dbc5690cb645e4616407999da04b4095888900f204b40978cab036e24d41a88018926b124c49a812d09aa138c72f80f0836f01e465581b7006224d608e8c96836f06dc65543c78b261bfc2de41b7823e307a03cc3c71a02315c09581b700f224d467a859521ce307c01a8cf1072a33b467c915720b2324c688883919564384028846706f5439e0cf8cbf19da00f464b812b1926439a49ac0790332139c26e85a72436064a03cc3c71a0206dc03c8935183e0ed467c4935806a33c41d38cf88d1704b4095847d022101e60db8c5709ce1354345803519e233e420083eb133601e4506468b878e34040db8d0d003633f460f89350d1601ba686c5690ad633c40208cbe8d171f248489065003645ec67880410d1632fa4b1c16f03ed24d6096812b0096012467a8cab08fa04641448cec836f33f4096812f036e0062345c15f0892111c64b82451a1906de67c83c71a02315c05384e705ca0b4c26a835106a6154c2ae8cf1080241641d383eb107e252c45b83d32386191c318862d1a2607dc3a687571a1a1a2c0db8cec8d170d4467885690aa624d40bd85b1047e258c34587150ce634428e1d059107a20941f583a708490f1e273812d09aa04bc1e3801906a233e42008c5706a233c41f589049a131a843af43c7878e48c46848199014e470c2bc84d509c64a442f08d1325131c7c229523189ce137491883c1081948c60538d09033215e495891c389ce13742cf840c9b5b155431a4d099a1233f46d68c1f238604ac08f8ced246232aa8e1c121192d36b668483c709aa138c9564d09878e33c400d8c571a12163c2cf8cf5252a307c1e68cf921be0fac1c8807515b534261e38cf10036315c6d68031007a307c65f8d0919f20ea48e1916f19ea210c2a087cf195601240374dad992e0f1c6788c571a1236b40198c1f19f20ea48e1928919e936b61e380a70af2010c1e6928f2522029a1e3c0a70af236b41e385a125224a3e94785dea5670e7487752b18bc64a463328d1295ff0f1c39885e482ef16842f240a7a522029c0bb8cf11b5a010401f8c571a0a32fc0ef8c9705a60b940fe84e709aa0b842018cf907da111c6868271048a2bfa947c72b1a254a262a090e7823632aa6d6c03f192e00d48738c1e82ef029c62b8d0525220b4c17281fd09ce13541ac83ef080a36b40ef8cbf006600f460f8c9702ee439e0908cfc82ef00f41ac84d509c6439c94481770b12116a944c1ab19d9439e0198c1f007a0b4c170816902e64a241d783971a0233d42cf91ab21ce)) (q (ReplayFast.packedGroup 6 0x4194613468b86ca0f5a321c02d220114f629e8d631abe0e9469d453d8a7a350c1cc8d3e8a7b0e4c1c88d7a891f15dc29e40af815e123c02c8af4815f02bc60b80cb09ce1374209448f8d1602bc2478c168a7b00b429e40af815e123c60f45ab802a158229ec35f20be4372247c4e709ba0fde065840e815f0d4c64b800b003602bc60c82e505b60fdc2d0848f0a7a08440c981b31a364664697453d8016138e0658078891f002c03c803b091e0e5c1d48d5e891f34ec1ce8d3e87ef30e405783f709c613540058079007600dc22a43f7801615e427384dd0452315c20943618196104a114c1b3235502be0338c39183e02bc1c791730faa02bc60f8c39071e45cc6a383a91afd06de01c8018815f02bc60f812b036e0d4c64b82291a4e01246204229815e307c1148d47036e0d4c64b803919ae15dc1b041b78452351c0118c19187204bc6b3804b07ee335c0f9803901460f9c0db43f78452351c2bb804b06c3008c60c83f68453306461c812d025e0d4401d83fd014607cc66b8021192e00646b3804500ba01bc64387c721c2190c6d340af983e019c61c812f04520d8400d8023004231240574361983e2b041b08353192e00ec01b8c9a86c3306411485692246361c41d8cf884532b0460f8c1918e232bc005803b006e00e4641865b193615a4891883b219a16fc66f8ca30b261be46dc8d2f051644241018361107a210c40687bb0452057c198908e86c320ec24783611b6e16ac29e4c9b8256326c08d8ca89907307c6388caf007630646788d0d0196320c02383f6995f2b0464ec353192d31c656083530036325a057c0a303e602ba624c3fd1a7d307e03c805d183d309e2b4835e983f442c033807900be034260dd0710ea9306661c81991832306c60f8c2300f201940cc8c191836307c611807900ba442a60fcc1f1a02067c65f4c1f8342066c66b4c1b983231c40cc8c17183e30d4611819d183530660cc8c1918ea308e01c8c9c983331c40cc85a11832308c6138c48983306646578cbf183216846748c278af2309a657c5a10af206640cd8ced1a26309e3968c269943112c3af4c9d8b0a07cc0bc4c91825a04bc94f4c8b825a04bc2ae801898e32bd427384dd18cb014c6324c69871e45ea61ccd83187231a40678c70987330e46488c6918e2328401d8351191635ac64bc12d025e019400c4c8b992e336c0108d0503363274645804700de1f1c87086431b5532ae01b80a29943325c66d8d4b0aee00b426a84e707fe32746458c6918e232ac61c83a9008e32841fb4cab85ca0b4c097802f03f2028a650cc9719b6066c6824c9f8aee00b43f9c7f321b932461d483b31922352c6cb8cb70892328264bc4e709ba327c02e8c969943046c6504c9f98d231c401c84e7025a1374097801906a6103c64ecc69019631c2634c091193a31a46454c9d814a139c04884dd00f2325e032840e99270184144818e99230e741da83b31ad6368c2a08d96991b142c09c4c7da0660cda63cc06522d131d627384dd00f231a463280d098db0e6c84a4c69817201e2632c059081d317628591fb205e432a62cc0b901a1305e03c8c590172305a62cc0a501a131463288954989b00b42bb902520be0d7a03cc07915eb2bd427384dd081a04b4097835300ea0062622c88905070a0c3fa4af585ca0b6c57a8ac0987b0d4c2064c278cca1782609c12d025e0d4401a80188f931df43af468b89ce1374066840e884b02fc06841b780de1f24832916506bd01e603c8ac0814f194c2124079836e029c61a8079025e04b41a98019007e327c08d8cb31d9204846c9407980f206dc0538d7f186a31b4097812d06a6006400d8d470d16335c01e8c9f1826046c6594c13825e04b41a98019003631b46bf868b19ae3af4693468b8752313434540a785ca0b6c05381b315eb45a445d8210814f2bd405385790b4e304c1c78c450cca177c3958c3d186230b41d28c26988b2bd46098c491ab60ea46c74c3d987a350c1d48d7a987b0eb41d98d3e9827029c60986651a6d304e60983c105a60b6c61e834709aa137429c812b029930f662c8d1f18260f0427384d515ea10042d38d1707d601e461e86531a5d30f626a84e3187a4a245f84c3d814e15e403c82e505a61be42f081af03ee31745904c1389ce135457a840100f2029c6228c13185a30f4613865307d631445e94c4589ba139c2098c45035e22ea622c07915ea31646618c451a2d31760ec8cc298a7142c8ec4af5814e15e4097812d06a6006403c84e705ca0b4c26e9097077a00fc0fb88bf0826314c62e8c6518d231644d881d915e931a626e84e3036643b48d9848a98cb169c62b81b315fd315e2d38c5718c302fc0cb4c5d814e314c26e84e7082604bc0968353003200fc62e8c9d2542150408d8cb098bb0ecc05f8e9d22d206cc6918c5785b60b8485385410531314e2d38c5318a23ff2629c1b3184531463328c48989b417c8b74c45803a066c7ad4c41992632ca60cc19b1985228686b80968d17066c81241b7836e04b4097868b212e1f563ea83af076a34fa3eacc2d074e309a345c1b700f204ac3458c13187a306c616865103b2067445083b10fea30c4406822b0662053429b8c488d1704b409783b7075e0ed41d18d3f1af6357c1a88ec9003232c401f811b193914f66cc883b1a8506de03c87d5034206dc29e8c6918ca) (q (ReplayFast.packedGroup 6 0x4a12913c329244d4d4e134858904d94d4635a8490a69f0f8c31a534d80c604526dcc2331b714d2e44885b885971fb4165534984d616148b741238fd21f8c0915347837e015c0cb53459ed2193c7b25343a3de23943f68cb2a6831e6443948078632201c104533f861e0ce299ec05b021d333e188881b199e208299dc0ed04d94ce62569036a66f145c0a153358b5e198a999cc7908214cc628d91a0a65f0c8c3c68346a6570c8c99540ad89ca022c1f180aca65b13842698454a6571e348374cc38a12330a994c37d09114c9e44e8892a64b0b7c12a81f8a3a347441a34f578e8a0c047ab81f909aa09843b152238622488a991c0f319bd4bbe180816f25dd4c863c18872a63f16c47b2531d8b42178298dca310c7e2732873d0e70fd14c66340826aa62f0dfc20853158b861cea989c5a1037d4c4621986d10d2e45d2987d2112247448c2b0530d9d8e3c8438b87aaa5130c6c28592892481375e70a819d1bad4c2e1ca8dfca61302c47ac53078b8e1582982c5e1260716743bd530186fa144c20652ff85be07da97ec51323d14bee2d2805d032519862d78660a5f32cec5a78b5d14c64bde284831b19d203fc94452f5863247ba129c25305d54bce0e59122a5e3015408a52ef805e07da976c8e50fda4b5a643c171190d4bae7a28774a5d3015c0ca52e7a05e351a884c1bf00ae4422972c0e704e14b8e36c8ca2a5c3141c6a352df838e41e296ec32b208141e61959078a5b703e413e52c98a260ca496452d9865241ba96bc50b219544b6030912ca5ab40ac24452d3865e1e1483752c1846648c4822874925814b461848336a59f4b3408a51ad8a3a0cbc8d652cd846a036c13452cb85e61d4a964c6eb0ef54b1e263876aa58b0bc44db52c38c421e4464d52238d7a488a960d0450e96366295fc5131a194af627385f29b0f0c046c38268a577058c0fd52b98c4607ea95bc37f07a14ad635a877a8eb31d648259274a563412c85b52ad82aa09aa8d6d1ad1e414a8e8c18f64a5431dfc890529f8a3246823b0c61f0ec14a5e35a8f20a52b02948d0529180761152947ce1b11cd4a2e1be8410a51340bc09b528599da41fc09b52538a36031c8d05235838e0cb462085a5217548be9178c8ca3fb13348fe52338e96072c1755231860205c4353826aa443029478a52138bfe070c0f052038d0234fa061c785223d02c606180b0a3d70e8c7d74e35845a2082667c2c704f511e671a8cce818b031423c51e3825a08d48204db789b236da8ecc0610325423e2e68171211d3d7627c8f5ca3ab0c348278cb2a38b0c3463e8cb2a3730d9420351b5a06604e28d9c30105be094c0fb51ad84b6420402e8c26a3570ca48c0519981fa04928c6c2df05a20b94454518985be0b44135517f86aa4a8a8bac2370cfd45be135826d007a05e258fc5ff163d45ae2788a1ca2d30cb40639074a2470f8c2f95117846a0062880c4f906ca36ae6d58452a1cf1f8c0934ec38dd23b0a85dd0bb0421435e2d186f4915322a417550978616425a863c0f304fd42ee02e8194a167146419492130ef5429e8fa827ea12f0c2459d5095846e0baa847c3670d621632846c2eb0396158261ec35518793d5e1808f56a0e30184840505f98fa432a827d0330665412600b8114a04b015c0c75021838e0c04057904903ed3ff616382089f2703cc13e4f5d86ca0ffa044c08903a53d6e0b781fa9eaf07e4127c24f05d53c8628e832f0ef53b2607981229d871b8c2b04e5f8f0a448271ac6d91e5138ce184904e9c371f0c19b4db9864e0baa6dbc1cb0be536c607f8509026d36ae26f83fe9b4f17f491a4da382d606fa6ccc18d0ac1365e1198d3e9b0f0b7c0ff46dd8be20baa369c6d30dba15826c1c2331c3535be0b181be9ad7144c2094d67838e07e26afc19b1f25355e3a090b285030e541404d5385e64a123e8c5950fa1352e1d38e349a8f0c6490145498b22152257acc9d15e91f562ba87d49a8714249454aff8afa2bfa69fc30123d534ee0288f5c84bf067c12f48bb80ca22ea3a1c05b235917b63a185ec88570d3c215423182a608c2676c50b19d933a618a8ce89a5f143c8d04d2b8a1e331a64dc3031935320e28c8c829a4f00b48e24d23875a45aa68fc0552075346e0318ec899bf146c66f43f98b0a0fe268bc0411e41344e0dd90209a230f2c8da4d0d80ca22fa682c041222d340618d903111b6142c67681370d6a03cc2454cf989da10742934cf59cd245cc0fb4cf18a16233446c903111b61f0c09c9241040a426a676c31b0ed533a628391b899cb141c18786bb24a60cea671c51106521dda66fc32b018e050a66dc5030a49335e3c68f4099a7146419780bd0ef648846134ccf8f5644823ecc10b0fb1331e27a8538998742ec09b4cb985b20b340fc4cb78826134429c4cb38a1203ec09b4cb18a0a149c43c9031220e029409c48af862a22ba657c525195342c43b54ca38a3a0cbc3bb4c9b8d461d7264bc2110106478a643c30123aa09aa641c6d50ee531c602e910898af1f1409c4c498bea19b2620c32d0ee9309e197917e87f300e40f9817c87eb0fd41fc84e8850316540118569211a446424e918d22f509fe14082c104fd307e8328ec28a9315942a44c17a022144c1e291b509f210b48dd4af58afa0ef48c48065117a2b0627c83dd229506de096812f036d1f56122815e8f8f) (ReplayFast.packedGroup 6 0x1fac405863f04363ff49b6511d983205145c18b8910122b2c26a8b6b14d650bc96b87eb1016447459b9247817e491288ec2210c7e491a60cca37223a20245188c1927af0c7c05f9074a63701842444c199832267a88ec4d5101228c488e82ff136e0bd44cf815713e608bc0a28987285e03e49e7881524574f5c124511d936e44744cf44d593c20c744048a3124561d1417f8347286628dc4cf84d528aa306698d89cc89ab13549f28c18a86748ac17f8a311012510c4db899f26c3055c1108f12a63718fca19522b9462202491582fd26c144760ab8221223948ae518831d028a20249fa8347245628dc4c3899f146a28cc2d886872686289c289931b038e5024145828911821c2c2499146a63728dc4e6931b2867086c7cb522b946220249b0511d9e2648ac68b9229223a101c5f653b789f643243af5361946a267c4db815710324d841518a32a6db0c6c07c8b5aa6c317fca22480990124be628c8f40a0af1274583c0fb26aa32ca57bcd4720ae369a404ca371012051415682a1160e2bda976c315286628ca583c98725da4d846764af7854227ca404d457101228dc17f8347063e051457b8a30901328c44f08145160e0b3416882d305fa496c4044b5ba6f24b5a404c809146d2c1e1a3831f146e2bde4c3850b15ee351c4e64af791ca1fb486589f29013261c57b92f9175a20245ad4af78a162bdc58392ed1a8d4be62ff93b726da4be2404c63f025208bc18a8741042e50b40e18808a8b710b46805457a7be0bf40bf9456a8b3415c3aa545794623dbc4db8217139920264048208a84f1a04a135455838e453aa18c3132861514e2c486b2a8a319547c2544f851a0aba9d8c30927611a7e313869f0eb904ee079813a84fb0c4c13e427b9ffa09eaa26c129130d512e2958ce8a89340fc46753d181f24f42a23c06120f94ee61828d08a7170c949dc4b2995da055c59450f3a2fa48a488e8d0521e64e2aa22cfc724523c92a21d17d24521d72091c3150a1603e40918136a7eb0c749fa53f785fe0c749fb544185fe3422a14c5ff285150fe1578f6e84970bbc125543d8a263402963c10b19bd333e46d8741258e333aa1dc2ef067150e61798754a7df236c9f784c7235150d63689434a86f1b4436d9210a86b1b6c30d467b8b4619eaa19d2d70d7a50c63f4881d25b550be189831b175d50b60e182f50f6550ae2788836a8531a1c3a852db845e4b6a9a3c54d0b0a4d1aa13c0e7049550961f18630a6870c6c9a15423a06a369a9b6cd3926da3f1aa10d0350ea2090640087b304820782a0fc6df095a1cda5f6cb1f17de2cb43008c02963f2fb42fe8b1e97db2fb4594541da5a249fc13f541b845e0c24968927f04f5506618286930ebd505e18282eaa82b038c27453078b9e4c1aa09c5850c59504630a86271d85466e188919aa33312748cc540f8a325036761877aa81700dc078467d8cfa10d411e538786364e1a2a3c4cd0a8d4d9e1879366a50308bc9405409a06248baa03c2fd0c421e64a02c4fb20cd1a2e2ee84b90d15500e17793eca80318cc24553ef845e4fba9ffc37d07a94ff63508e2ca7f70bdc6d353f98c4619c2342c685231d4fde3ca93f585460d1a684c4fb1a114f863ca93e0a7e70d147b453f18f3a4f829e3c0fd278d4fbe3a086bd199d4ef69de882aa7db0c3c19b53eb9056236c8f751e78d7a479a9f4c309061e2eba9f3c0fb0249479e18a822f23ce33b2863d0c719bd4f962fa924aa7c70c7c9f0c2ad068d4f7e18e82a1068d4f762cf8560a7b713f430f9144a7b31a843ad52e38efa4b8a9ebc68109f61d7a9eac3290db24f4e3c48776a7a30c4c9e7c81b04f14f3619486d90f121dd29e5c78525c54f263c49120a78f0c54365910519d10cce1868332a77716149dd53c5838e41549e1c1f9278300e42bf817aa77f1a547a353bda06232329ddc03302f54ee6818928505be48ba9dbc63f1f954ed62bd8458a76715fc0fd53b1a0a249fc19953af885a4eba917c31b245d4ebe35a848aa75b00c40784db1862636c29d5c54d0d654ea64668836a3eb0104798427d81fe142413e91f5026d4e9e2bd86b2a74b0c7c1a353a38d4a15829d0c1fd03f200e41a0539f833a066c6f5539d86ae0d442294691807200dc134468d8efe3b1a29fc6910a7e1a329cdc2f103c14e6618193490ec54e5e181800f24ea4e56136803d04d54e4e3c19120a723142c18d8136a71f0c0c357938d89f61d8a646c31b191941ce1b680ef20e54e2e27c840509be116a9c4d28510554e1e19b903325ad2fb63038beca70b12fc236538386fa4b5628992d4a70312ac216937f86ca41ca9bec17304dd4d9e947876ca473073491c40c5818a4d9a32fc7c10cbd4dee1f1914a9c6f3d9c77f81df1c6d4de68fa8278a6ef067c6ec537584d24d4c0bc53738d4e1a5c6cc51718e9645c29b8c42d09564dbe27c836508a54db6560854ea6d71d0418981292062236c6468277014a20840e08210a6d3041c0808018a6cf49e49b2c18b003109de18a850b19da09dc09b50958e9242529b1c037007209ba9b0ca3313e61af451b47c986061a8c3e44c8f89f2323a9afd0cd183f307c44847af984e121420846838d061eba8dbc6c1236d4d764358468a6b710d42745359867a4d5e1788338a6ab1fa43f18124a3cb104c20883e323c94ab634092aca50b142c18d903111b6))))) (q (q (q (ReplayFast.packedGroup 6 0xbe43a944438cd6464c737825788a611549488257025e536212ac51f0e4230f43e2825528c509ce277891a84ab19940df81691b4617d405780b501720bec3cc879d04e60d4c2d39483222e006421880ed019642f4136847d1a3622fc12a844321121d2ca194273a95652c425d8513085a2b046d682728f8b1f14390851f28c51f1661e85f5015e199439080b5017202fc28f82fb0f321e7463c94b10f8a529c25d47c5a95642cca5194b10976144c2168ac1205218d400c86b101de1f1261ec5cd0a3e19ac39594a10cd61cac39080b50172147c17d913b0b8e176c2e784bb0a2610b461e94c704e6150485e80190d224aa2139cc3d216640a4206856107ba1a743e2827328d944ee335872120db02fc445c0b925191c862e6851f0822454c06887210cca1cac1e0906d0a8252842898d6b217a0bec8d083e5281a08dca6e472181a2147c445879d0e424d8c7a6c14d0a36468420983e50145222e335841106a603446db91530b9a147c7a68da3037e01942d3816926761e94181875724ee08dc8ba814d04da11ec445913aa67717d405782fb067e0954a4f933b0031527e0429279293e0baa7a6c4110a3e19ac1a980d10a8e173461194a50f4a0c0c3ab94a3273252dc9b18233029a3d349a69308a94b104428f866b0bea02bc1a980d11b6e0bec3cc833f2946529404d809f158200641c084baa94b528c2088353292236b4a5254dd88220d4c2898f4d23ca1ac49b154a583260654a528691018916ae43a89ae87170d4c9ec9095071616aaa48c0110016028a353c6a726c5448e335871f0e26172c2e1841122a60d4ca48917505a2448aa6dc7590c4219aaa6cc08505d52a8e28185050a022a8aa6bc4db081d53561868cb2a9870b648de92cf80c240ea95ecd0d0821095634e82550dba15827a6c3531ad60e247a647598cca10442a391531b6e0d4c2cf94c30f4a1d6496782e52579530e2e587130e3e530a6dbc4db09ca104a3acc5470b3e19941a987591b6e4b3aa69c51309115346031838ca99f1f9429354cd8b4e1582a48c5d90e261c7c8ba9490a997128c2508be6a99335ac1c654c785be08dc89154c59e6e121aa61d175261f15840e5930e8eb318842cf841309a20f8c3ac54c1a6d23d623e2c7c508b5463683c82e7231952fe26f84d108ad52f61dd845aa9770c0c3b14ca99952149a8f9d1f310f152e6281920ea96f0b5c166826a8eb30c0c3ac8762a96b14a4860d0c1067552ce25c83d4a9630f541e98449088e0d441b4911704d952be1878d56a92b525467754ad86a652ae26d84e5081952a62778a16a94f144c61e54a585be08cc85d533ba22e4ceaa51c00d046a03b49ba54a1a71e1e92a4fc233032d527621890bca8e308dca38549b875e3f5aa4cc74b0c6936e60958db8a92f18849c75495984a068469454939c0a3ba408d8eb2a67f0bcc99f54918b86172c38f866522de0b7c891449f893e262aa47c87513a552362d3861aa917492423291bc9ca3076c0ec8e50a913128c5ea54878af615fc135548585560a9c3d25483863a0c7c74e546b8d7a27c2a2ec98b24e625f2992c30126494f3e1a287a4a59f0c0c93a8762a16713349e74caf8a0632ba3b8c72304e1173628f878d0b9a51743b8807b259d1dc63c692cf0a32104c1f283e309ce134426f841122fe46843bf85db0ee219aca3592092165520612d8486a55303bc0b492a928f951fe18b91b4a8cb519424f9466a16742cc74e47c59cd209ba09ac5050f8a04d2a3ec0ef28c305a4021540d8d22028a2e6c51928ba104c1f283e309ce134426f841123421e3428f85cd0ee24b3e669814ca347167c8c9913308b603bc07684bb24c200623b8c77f0f1a1e141e083c30cd603440a68f2123460c040f68770a34750cc07780a28b9b1e143c6877f28ba147c0a6851908260f941f184e709a2137c20891a1187a1d1c1978f2119a6309c1c0837d234617343359461250e18d418090b3259d17362e6919308aa03b4a068114a8f7027c00c50bd846a42f2a06c329281940762c2901c9b5b15346d65291814603bc94854798b3e464c2f286b108b203bca3641e78a0a079c09a5477806a0dc2a3ac6b104d551ce27784ed144551c634e8f46a8df128c24b84a117b1099e68b845504ce114aa36c0ed003151ae1eb836506ce18d2a34c57d08a510ee221843aa11b0c04846546789462852a32ca1508322882a31c0bd02994a667f590010746381261cd299187151862c2863528bf0c040f5816f27b1517605e851f0f1a0532a2bc2f3066d435e17882f313791dc6736877108f6435a3f2c7e5026d46d628281e7026d096618691b4849f09641274e6d8e8e08cc736545589461284570544585be0b44138543387760f0422d866b0d6218d29f2c4ef2595435e3bd909521ad4f6688b82eaa79f134420653a3a06a21d271ece3d03be3c1a9c2c31725490aee282830d05753a8e7688ddf02363a8a9b6c8570a514cd625187089d433d8c6ec81211d412f1e24b84a3178d412600890488deb157c2ac86f4a45f40c40e38325245d4be618b93cea23b1a549d1509f87ba028484f4ffd88364cd260cc4fb27b114ae2958d46966f0c3c1868aaa89ab4be426a4acb862e32ca404d385106d197e32f88e28fd7510c9b044d598324474580814517062e244048acb09aa2dac535942f0fd64f5c59b47eba5ae) (ReplayFast.packedGroup 6 0xfa47da44058ac61be47e68fa31e4a00b429f87b722f5048e389871b0afe15e42be8b1f02463e8c7e38f250bfa17fc2474123963e1c4c38c870f0e3617442bf85790afa048c5948405044a3dba202cb6d1f9a3f1c79285fd048a2edc75591d109f2114c20280df28152ca611f85631f463f1c79285fd0bfe00b46654b1f8ba2172c58a8a1296374a3c9074b158e261c6438d857d1f723e8c573c3a51f692b7e5948b828247174c2be85790b9615fc2e8871b0e1e1c643898adf15ce048a577c5050a4e42c46764123a5522bbc0918be11636088458f8b771553055c77f4123a3a6048c6d5814b15de4aa458a8b1f1552107c8034aa9965a2e1c5f7815708360012091d2a90296051403684a109362fec55486df0dae11645d68c0901ce048a8e9d2a90296300c8e984a11b5701b46f44ae7a6c62b9c2be85790b9615fc2e8871b0e1e1c643898aef255236ac966814b17d94b367dc84a11425474e22c803100fa004c0188b1f01e1474626f84d108a532a626b8538963f0beca5b8346962b033c2034ae78e261c6c2bc8fc70e261c6458f870f0ba215fc2bc857d15ce4742589c50319512b9e2ff8ae7259a4e7458a849723a62c4a9dec4f908a54e76250849b23a62c9258fd1d10af2172c2bf85d10e361c4c9b1814b0bfe17f458f8aef09422c4258fcaef163d4d8e2bc871b0e263f1a99dcd0d0dbe418a8e8c71b0e321c4c7dc4aef85fa474256fc7130e321c3c38d85d10b9615e42be85d315de2b7c6d5c4f91b552b9e05081fa95bf052c5738adf26762bb2573cae70bfa3f1a573cadb26762b9a577c70f0af21c4c2e985d10e361c640a592a915c62bbc99dc4a11f714b3627a91510a71474e27c91d2a5530bfc3ae5291894614a293ec0f9062646d281bc4f3095240da23ad2870c5a1d2c23a526d845e4f1a91cd3bd067547de1119356a3e70c3c70d8526a3db0bcc8e0ccdb1c37386c44248c5918a4b2a8dfc2f3044617fc8fb9356a3471e54925518d8d4652ea8bfc61f217944ee89d8336a2d70bfc3cc8760a2774db441951238f2a510285ec791183141b628c840c9f8b184c8df46258c4a1aac3b14f4d863647ba732c2ef066d368e3c18f04904f1d040e188271a8d35be28084950a49346ea64841099e30c646574cb188b6115c1dd91728503012c1404c6d809e31b234fc3050d3d30f6277916a8fab00a43ea4c1b818248e257ac2e5015e17d416981fc917f0c6c65847598a1649b2308c30123d90e2e02d8e64832713bc60d40398a3e064c01c88bf013a02641c580cb029a146c193917f29810e2e28f8193117e032c28f81930072053496f81e79d3a1042056c369293a006201cc193015a147c45f838b0a3602f401c872f04ae104c2a38f4d29220f9401d81e680730e2c05e80ad00720c9c1448f588073064c28f85cd0f4a0c0c1c5851b017a45fc45f86110eae18642088f4d006e00e413882d7046e169c8c68e9c8c23064c28f85cd29410e2e28f814d03270d14056c0ad0326147c2e6879929b6032c45f4193815a147c0c988bf0b9a0e2c0658758871702b428f8193117e026404e85cd060219ac2fa86110c3a07cc0f680af0a3e22fc3d280cb0715232e1848d52871710446db838b0d5252da45fd46301a1064e05688bf0326199446580cb2575232e0c9906d117d064e45f80cb015a19ac2fa80af1ade02d405c80bf067e2bd41808c790326232ca4594ab0ab2517c9664af5815a0c040b781f705be03bc13448bf815a10446db80d106a60cfc04e8099117e19ac2cf8c87298e4c3c57a869d1a7d2bd62088353015a36dc068833f013a026445f866b0b3e028487f91530a8e1e7428f8af51879321e2bd8c86987b114c358869d261d2bd61a983c1234522fe18085f50c2218740f680af07151f161858cf08dbb140c8f985248d4f11f4a6841e78d524e7493e906b1f8a11620b4c513115502b60b480ad0a3e079c1a9814d0a3602f406884131e9a0f8c9b192750eae167c33541e7815a147c0f3814d04af146c05e91a083cf147c05685cd0f4a079c0a6851b017a104c06883e31e9a1a9c31a41e7829a02f48914169882202f474d80ad83ce02b42fa80af0cca095c05c80bf0f320bec19f81690c1e022484a844386a652320b4cc7902d2368ca4c42559bee0e9c70641e7a95602b42fa80af0cca095c05a80b9017e1e6417d80cb067e079c3078e6b01120d441b693d883cf52ac0b4cdad0bea02bc0c981971b4608cc36e8634815b02b412b80cb228102b633580ad04ae05a42ed88ba82d319ac056859f04ae02e41c68353016a02940a2879d0f320bec12a85cd0196110c2e794c70f8a05a400c8435217a03cc08281e7117e127e24f9466917f51cca32813483cf51cc0f3945d131d1f16135826908a251f4a36444386a651e2056c2570196095c05c80bf028a0bec12a8079067e110c28992fd081a47040564443a9560cfc17d8257017201e433580bf028a173494685c7035e065c11982eb04d609a48ca94c284af095420880d104ae199422183dd07fa35ac1eb8d0c8887095c2fa80af067e03446db91530a8e1e6417d82551b5a5244a4f929084af034417d84110cd6167c1a982550f3a151c8a98db7067e110c2e794c70d22176c3e2837104ad1f1606882fb082219ac2cf835304aa1e742a391531b6e0cfc22185cf298e1a4457a8e6e8e43)) (q (ReplayFast.packedGroup 6 0x19ac1f4837f17a505e601981af02f207542b280030f9a014c1308d5918be332c1f68549264e1822130c033035e05e40ea84db06a6134c3a584e505d219ec2c8856500b2000c02983e90c12227c44d90931122416474c8e6318fe00ac37f8261189e0f0c8d84c098006192c2fa8d4907d21cc402984d309c219ac5e983c318122c526b2c7011a6535160d78db31a893586832870111221522001c7cd1ac2000c6c287d18b0a2c52001cd210f9a35841408d810fa2362c6428d4100a606bc831828b1b1a36242c986730ad20d242f58549112241948c7800322f51f460d78db30fa13516954932c990b1bec3808d8d1a421c746be4c2b8e961d14a094bfb89ca535a45ac0cb19091f4699692a91a411f3626d84e506e6103237bc72f0ded16de3a487470b4a0a2c378435b8ad219cc37d85b71122419445a8fcd22f60d6c34487cd1875098637d82611b3514ee6d486fb1b7509860d78db32659014e1c7805304c239a429d87d1073a0e5c6a047d1985e0e44614453b80a60e3c1308e690a7630ac69e83a91ac11cc60d784e509a6100461183fe84c309843e881af007a15fc0bc80a100a614ec3988f370fa206bc1c78bfb0bce1cac7e5473184c2014c29d84491d2e30ac6b083b31ac909863e8838f035e0b5426987450e8e0b8c27087310bce2fec61193c11a8a19b4130845704da14dc9e7426180a614ec13084471a3a3a5e74b8c2f073230ca74bc39d074235f26a2c7d1035e0e3c39885e717f6308c27284d307fd2fee0d784e509a62fec68b84008e631f44029853b035e134c270873123ea456479b473185aa134c17184e10d52115c398826c97f71394269862308051f463e880530a76474c61b47d18a76014c8758c2f07463582029c7d100a6136c29d84e5081d1f461c781af22cd192632487d11aca0e446be47d1874a0e4c6b046499a7a35041cc8d448a770e3c29d8bfb035e44ba29dc53b050219243e88d488c9314ec1da864899971be437d8d1924323552324c7d11a8118262f586490c112fee29d8c290fa3162c58a453b8a760e9c1d7838f035e44bc617453b835e0a048bc8c37071e44ba140c57f218906be0d681af0a760a042d38ccb0fa22fec8bc8c3697f70ebc9ce47d1985235241da8d408a7714ec0d58d208a771f440d581af033214ec5fd82810b4e2c54665856302da05ac74b90f50caa16ec44890651a62346287acd49196a008c1f4804921e93a5e0cc86331a52346464c865522610a0614081ab1a3934c60118e9897f706ac5fd85851a592fee14081ab1a3a2c563a5874906a6533229dc7d1050206ac0d7874b0e92163c665853b162a35a46d283530b0a158258ac1af03560a043e8858f199614ec3a587490b2234b42c2856106a635c229dc53b0cb21954681453b9a3214ec01183e91d2d1f460d581ad18490a060d581ad050230923e6c5f90006463a140c1af050206ac69442818502332c2d283a30b2a012c0d5819919de34c469a865117f64522140c3a30b2a012c0d5819919de34642b482810f9a2c5486687d10df2191c89e8d388f9b008c3e6471d8e921d1c38e9362a7a722448328fcca4331d243a29218a78f30bc1d88c32a73b0e9c61753638b4611ec37752cd9aaa1c046a252a98e921d14130872928a5486613094528def0d1437b51d39ad20e746c051798752360289ecfb91af93f2e7e58d789287255c35e8942a18b1d2c3a4835327b93f362b483af22f135663a584e505d2136c2698d591a7a0d4c33d4bfb8df62fec69b4fcb9aba0e5c6254fb98e8a1d1c29b87a09e6f3cdc6198d65072e351279bcf3718520e8469e4f3787260eb46154e439c8635141d38d7c9c870eac1d88d409c5f0ec46904dab8dfe34d26afcd5f07360e9c69e4d5f9ac20e546a04d4f89a613846044d378dfe3492691cd0b0c9e33ea665c74b0e920d442c58560983315b41f4835a981316242294bfb888e34ca5dbc1db21b92eb60ed8e2e965b161c81b4b298f3a0aa49d24b1f883a17f40c94b158ad20e5488c470f8e1e444a573d13d08b522e618784ef23d9210631f8d56907f188c33647cf861a1414862471b85f217fc0c94719860613dc90c45d186464f4a247c3dd1171101602a91b08247048c7f88fd5074a3fe2091c123080a3f92091c3730732123a053c123014e1c6c38987191f720e3c2e88df107423eac22e883e8ba334dc69c8c171f560e647da41238e261c6c05381231be20f2c01a8573836a2afa091c7190e261c6c7dc883f014e1c6c38981231f560ef422e41238096029c38d870f0e263f340918f370bba17640d78f6f1e4a15d40108d5f1c8600ec8b98fb506e23f1c32c81db01422c5a053c7130e363e8c38c8fb90e1e3f340538df11a46210c3e780230ba215cc02580491f563b7c22e85dd1e6d15ce03781990ae520fe08f8ede8f6f00f422c4573823e1eda053c7130e363dbc2e8871b0e1e1c4c7e68fa30ae63ed40678e4307d60d6c41e882507d6029c7e547b79e6e3b7a305c3ef004e353c42045d18e361c4c7d1871915ce3ee22a2cfa507263e6a247cfdd07263fc2202c391200d048e58a812282b7091475341238246174c2bc85d10e26056c60c8ae282b71c4c38d857f1e4a1c4c387871b0afe15f4091840502b6055c091857d0af2158c38d870f0e261be47e68fa31f8e45ec41e883f113a22dc34485450c16) (q (ReplayFast.packedGroup 6 0x12ec2898356920b14f4478855d0aa618c433286351202048c17f855906a644cc859875e91e315742a988f126da18c2478c00f0a7a0d4c1a88fef201e3f6c804839526da31447c0400f91e224f42fa800f0cae3e0a007c8f10a7a17d4482891b127224f4207890f0aa6003c4b08f77188e4f0248dc7990ccd2416478936d127523c64788905129617d433687990c0e246a4a5c5f50a7a15642a983531276177c85991a2927b4db4805893d1efd24e649c894b0c02255249ec93b0bea154c007864d127a076c9e0c005271e05f2623c1db0cae24f20efc1df03b23e0229ec353082202941aa840d0a36146427f9301188e124c207890f21ea149443c90310a7a4e7664688eaa6db15742a9866f0cd61e6431a4c4786a610441a88c46a6c71ef43aa5217800600140ed8cfa92e30b9c90b493187360ed46f9453d9262350c4b8440f8a7a103a932c44b04d143067ee8ff1072e382a7bbc35306a210647bf8f71072a3dda714d0c10a4925ce17d8e2892cf5164920493f861a47da49dc93b12e624fc3008966a11702848455217800607e274bc41f0832258221ed26524c510ee181921686af0d541a88357087a10ec74b532f85fe1e0c1a3532785e6369a985c2ef25a14aa6277927ca27b0bec89e5219a84620b2903c77d223d47861d18df4a3af0cc40a651d3892e03ec8da519f843e4d5a8bdc29d1a7d45e62e6906ea2cf1dfc96c51598c4250128a4c32f24b919ee33d8fae99af475c43d46f58f1a0c8c66b87750a2a1bd289ec2a9068d306614d8c18a25f0d4c1aa906ca1eb13b44824f3980063ce23aec3050c421d72875c30523c142c60ab821f1dfd426e3438f6aa0b71e0c26a50598f321884925504b8c42359a81fd03f25393f3617791c49cc70c3c7314e29853638a27e5c2f3238938e617d86a91c713de617d8e389e6f1a8c74cc30304d93a5e27d845a9cc70bbc9f593ec9cbb08bc360827c9c7308cc14d826c9b570bcc9684d9d8556058c1374d9b929610744aa4d7986321b7229ec53d096a24026b9c1b1032935c61878cae9ac31e241a34d5ba16214820bdc1bb02f5103e287812306a60d541a8840f019a0f444804ccb89ee14443c0853898d7048c480493b92762584303893c927717f42ff893a97af3de478181df1c7115161f383628247332c5eb838f06a60d440918c6b1ae20e646ad8d610a8935c6635812319962f5c1c7835306a2356c7cc8d618ab2154c6b04c6b99962f5c1c78015001e0e4c1d28c6b00f935860de872d0bc92ede2b88bb682470d4c1a881229ab70d4c1a88d5b1fa60ec47e74d5b873e0e647ec4d5989ee34de286853899970d446658d5917ae34dc0de8f9d07223eb2665c35306a23f446ac8bd71fd60e9c6654d5997ae0e3c00a800f00f9353e06781fa9a8b076472b4d379a6e3f5c1ca90009a6f0e6c1c88fde9a634db446b4c1985f64cba5ebcbd71831313628c85d098330d4c1a88c191bee37fc1c88e0498330d4c1a88c19073a0ea47e84c1986a60d447eb83971fd519262828313299d14f6698835306aa0d5c29e8c4d0a6e14b429983911aea35e4274453d86a60d44324853d183119261a983510c9130661a983511832048a698c35306aa0d441ab8d31024614d429786490a7a13a2698c3510a6e14b42998d5d1ab6412a635cbd706a60d447e783ab1fda06f47d24bd797ae0d4c1a88c6a99973fcc0de8fa698ff0ebc9854c7b81961042635cc6b1be60e646fa4c6b874a0e4c6fe4bd7875a2f5a631c2330602481a0a9c15102a61eca594c2fb1651313e10e909a989b14dc29685331b1e36448254c47819a0f42615c5371fb930261a983550a36302260cc52f0a6a412a604c0bd081d2f5e1a9835107660e847e74ae9819e2526726800503b23df2468c593075615a437f905a850f0a1c8a7489f8be2084244ec54d0aaa18c244dc057236120e602383b500dd1fce02580210fe51f462b585ba8f9b0be42ff84ef0ea91cc638685810eae444a37bc3eb18991a0e33581fb162d19ee0ce8f608c17168c44146098082000c64e8e5c8acb1b6c24345499a6e36ac6ce41af853e42720bcc5370ded000e001858b09ca136c029cb150819000e00181af05ce0b7492d8c78800705e403380030e621f3402981af1a7a15946b483d30a9235b46118c6319ee0fac0d08ada8a931f3469e85651ad215a4001817900ce0f4c1a4873100a61d141f48d3117ae252441c9065112234746a28d731ae217ac2c886830a9115960bc87cd1a7a008c00180530aca35b42b783e906be20f444e860903aa35c4325919e8c1315fc0d7874b0e92234400782818b4215820bcc179050252aa2b2c7cd05021cc461586651af105e6a5581790aca1f4461d417982f2159601981af06b6353c58a435b80b20f0c03e417982f230fa130c6fb0e02311c619871d184905e6001817918520fa41a48c370b22192c2fa873100a606bc3358ae91136525402f90ad1a8a311c1ad8c4282f3000c32585f50e62014c0d78c090aca0984335860907d2182c5e983c3113603240bc8c6b0b1219ec63d489b85ce0b7444d46098c960b9c16e86090192226e1088c788c1317d417382d503fa317c1f681dd16410986001873100a609842c486088cf7358460c46098c9617d426984e119e619ac1f48bd30786114a130c0030c9617d41a9873100a61d2c3a4856119e6) (ReplayFast.packedGroup 6 0x18d2072c003000a06746a0802d05ce0b540ea81f710ee4244448883b075e0394617422b80fe00a41158463074e000c2c68ce1033a033c2b7458d8cb6000c2c685b70332226c8ab8c9519ce23440bc8cd48b6f16441d3865b09a613842db817908a516de00187490e8a1c8c2c086b304c644c464a458d8b220e9c32d819d26bd118e014807f04560e9c2b4865b00060d8423181a10ade164441d8d4b1122190c62a456f8006338437b8c7688c730fc0018c1d033a118a1b0c4e509b60d82231c56904bf1c9c41d422b8006332411581d918be097c0678c2884bf000c664819d0cb6097c69e8b150b02000c6648021076a05e496685bf112a44e441c88b48457003c0018cc9033a196c3a487450e8e118c2b78c29076a008412f88771a7a1fd484885a7162a203441288912422160411585bf17c22f8c2148d550e0222e22b7c2e705aa000c23181f701cb003c01782e309c206c444d8057226e03949004463800633240ce865b08c630a42b781b11575118e0018cc9076a008443b90911aa222442c887d080ff1bbc014807f1a92118c2b7c1791c85118e6a48003199235340ed8d410cb60b9c16a81f90cd62c5a03fc4d309ca0ffc3778029000601fc2b785b70b1a1c744ac865712c200146c59217005a067423188771abe4244642934a92c3256432b83e9074e19ac5e9495980060b9c16a81f919b236040ed83e90cb21ca63358b208e3b003c3a5874912b116de01486ef00fe134c27283ff00060b9c16a81f90e46258439485930e3a2af41f48b1103b616dc6734abd8b6e363238ec3a71abe390c38e8d8c92c300a400182e705aa07e43778cd91b02076c1f48b110fab0e940bc8d948e53134c27283ff00060b9c16a81f90e520e9c6af83af000a30bc0ce80590faa0fbc633802f22851f5690b81b115791ca632b856f0006118c00283e91622077462a87290342033c60e4729a0a616ea231c6570ade00b40ed846280ff000c6c28cdd1b4a196c2bb819d074e1f5439187290b2616dc03f47d5801e3694001874b0e9216343ea89598b1e15823eac00326be3372394d0cd0e4f190c44846ef836636dc445853b89ca136c90d447d83ba31521e3c74b0e920a02037c7490e8e16743774029a956000c675802900de36a40ce8d1480df00a44ac81991a72134c270859f0e4e116c26984e115fe115a014cd39078e368403780291b52167c2a0844915fe32f465381bd0236312a014c06f078e36846238dbd1a72000c67585a90ad6164c23e8ca7005242444488d91088e14ec2dc865b1a2900a60018ceb00521d243a2815f0faa08fc6dd8729222111f603783c708923682037c9611896307c0018ceb1aba0f1c6d08d1500de36a42a08cbd0092327c0ed8db5078e368469c82298af208a2037c9611896364468a8c1f000633ac6ae802d078e36846238dbd0b26196c86688951a1a44e423e806f009232f24b0cc1f1aba364468a800319d61bdc4b04c1f9aba307c6d483a71b21307e6ae8c1f18960ea46c84c1f8b3e0f1c6d08d3909a6138402c81bd181346c4899845a878f003c6238dbd078e30246d4859f0e961d242b0849309a613842bd84529813000c6758d5d0b261bfc1d58c1f21a90f1e2d38493188e136c27083c7091634321e3cc47181231446358c4b000633ac6de8da90ad60f1c44890910042057c11f8121126a329a635c7111a7131466048c511b513026007874b0e923022628c3b11b21311e69c8c4722ae312a623c45d197a34e438e811f1b413116001874905aa1d141719265274d30262be856092c3033c64049599a2a06640018ceb0336226c6254957885a12a42294691801e0c94119904523c604bc57a869126c9255616f82d104d125460208d1722be3cc24a5c19d03b231120f1c15703c5250e007809b28f524f66f28deb0736379a49dc00f036e01e249cc00d2251248e49189391c9a0fa4723493987da0fbc7eb4923a006395c1f58fe0923f02ec0a64913843e0cea207c6bb241d003e0078c09081e053247ac2bb2186081436e48eb8a221dca1aac5d70cd50d4e1948778801f003c4898353082202fc0528355081a146427f814511d6247c47a92e71919246e18d8cb3092e49c2482c8790a51210611791028e4b0c7439245598a06351a139c31910810056191932e801f09cc00a8559001e0bf43ce93f5120a065a48bc5d90cdd243e07c8648920b003c17e93f50ab20c7c0e393e3217524066ad91a484e7103c4878901225e0d4c48b891f0a06128c139852510f240c42088c09014a4e72480d407001d23c63c18f40904f1e5464d4725853646f237ac31b19651bc627787208abb0d147b24553868a06fa29ec319104d0d4617f93e082470c8c3ba400f801e0d4c1a881231cd50d5e2eb866e82470d4c63d400f881e243c2ae855306a60d5429e800f081a42cc289835726da048c31a866505fe1d7c63587250975048e207890f0a7a003c1ab90f50ab200541aa8d1b014a0d4c20685130a3202fc604866d0f3a1bc425d81228de3256452f892312a2255c24a92a486af3a5c6cd400f8a7a15642a988f106ae003c2f185e50abf1e74336400f86a2003c1ab8fdb06a63fbc478853d0ab2154c2af8901037a0ab41508e090bbe1bd4378839712b2250c03f4901801e3ec41abc40f0aba154c318863511e224142ec853d1202048c00780af295a)))) (q (q (ReplayFast.packedGroup 6 0x1b8407047af8f5e3ca2394c2f323f11c9e1be94d28e3b17d49c7471388ae24d422946f7885a4492377c5150ee51b4e27b918a8d4f4d5409b46858a221de2341c687118907c6144902483d707ac0f882ea827f0e6c21090f1027d025e0ee80968107020c01b800e8aab15542ab854d0715190e68b901d080d186e18294190d3e419c305c61501c116fe36c8ce28b7b3424166877486670bcc11283328b6f40c464680a51a5d164e28688aa8a4714143f285228b1b14641f18412801f003c7f440ad801e02b22b8c00f211915be007930e8ad7003c88b4561801e4f622a4c00f276d1516007911c89c3003ca0844db801e4da2269c00f281d11f6007943488cb003ca1b40c5801e0312231c00f26e5118600791e48887003c98440b1801e02c2202c00f1151100e00792c087ff003c76143ed801e325a0dbc00f036d0f1e00792108717003c6cc4375801e1b4a1b0c00f24f50d6e007927685bb003c30d425f801e49d20bdc00f240105e6007838a82bf003c87e415d801e4322072c00f216d038600785608033003c00c4053806a01641df838d15820dc2024c03302f50116277850326c500a602280292956169c68682e305ba1a9c23d82991d3a0b9c92d4029809201143a581790052152412f860b078d00a6014819902f201242d4804501c2014c39c933b0332139426d8417017e4bea029c4e509b6161c02940e181ca2852037c4650532063a014c179008a00a458a858701ca012412f800305c60b5413585a900de1ce45ba815f007e138468684db280101be024804502f200a458a858704be0d84072845d162a160c03780e111224244656811f1a5a30940ae835a81c316fc696865719dd00a6022806f001e01242b58045078e03943a4874b02f200a42c385610b4a0d8469a8d1d08c20dd2014c00f009215ac02283c706c205e407285a900061d2c3a482d509b61d1c17184e104d600a42c185610b1e16942de84870e72223c5ec8ae117ce2dd48708507030e34740708b9708c20c544204029808a34b400182e305aa011413580490ad60f1c1b0817901ca00a468e815f0b2a446401f888f21c203843198cac8053000c17182d5008a09ac02483c701ca16a45ba87390d6a00a44b88afc80531d1c0728b790e8a2ddc01481db0bfe2dcc3cd879d16e22db4281830f26b2483a1b0c0451a4905e60728049008a05e40378d19078e34741b0819d19dd0f1e3a484db0e8e138437c88a70a910d862b58727223105e60228003198a039402480451a3205e4677819d1a421bdc1adc0cf18b505e62d4800309ca136c0df817884c30bcc71992ca84bf3594692424591ce1f0c96840e5808a01247178d2480df000c662404981ca011401480030e960b9c272874905aa134c3a2806f048a08ac12f872b1f7219940fc828119de0984612804902be11241ff8d2106b60d841d48d1886c31d145708ae315761a1c0ed8dae86b7000c6648cdd07520fa456d404980060b9c16a81f915922ae402483a9073a0d6c0ed8cc9232633321adcd4d232635b2140c00f260d098661280030336331212fc7450e9200a402282450456134c2709469001e0f1a122c00f0e961d2416a82e3290e0a02115c71f274d057e0018cc51a66091464c406f801e039402280290e961d2426984e100de057c2d081b50ac210142be845482bf033c00184e505aa134c17184e10e563ee4622866504d6100c688845b006218ca037c029008a033c27284d309c201bc3958fb9188a19942018d1108b6015c0da91b080df00a427284db09c2057c389806f091206d40bcd21b18f1057e06684db09c2122c8088bfa81cb01146944047a78e0ed41db8d7c808b011437780471a46340a023c0290dde0114023407fa74620b2023d4ab000633040a78d0b1a0616442b580470e8a2c5403f819903621f44610889121220394010815f19e6161c2c18d0f1a0e19ac2f58be112a61a12072c00319824f4c3e8407f80ca343426d84e121da42b403f4047808e340c67d83a719e5011e6818cfb008e0ed41d88c2119fe00d40d8835a808f340c67d839b19ed011602384e509b631940228047006a450a023d4ab00521bbc0228361008d01fe0bc848a8093485c6c240478092011c27284d30806039403f8d811b4a31bc32c83ed0e5101fe02480e5008e000c03f825f182a08ac2c38b1484bf196c1da86828457196c07284d309ca100c0018683076a0ec461d8c4318660fb4130872f1645039600180e508fa3372072c1db03b231ca03fc003000a36146338571033a195c444894b2122080c44880650b4e31e40cb8b15054a161c55e8d8b0b2642aa024c0470e961d243a285830c5e110c31a404780060b9c16a81f722e625c2022c6ef0006039466c8d811a9215dc03f81d5045630dc1d4819b193e1fcc0228047009235a46448cb50512169c630422b85ce0b5400180cf03ed01fe37780e51a92360401487d50dde0394014807f02f2000c66c819b186e066444d932c80ff1bbc0728d49000633642bb802d00fe00a43a5874909a61d142708179045618d41f38d2710861eec0af823f08a61c8c359422b89a6138494340e580fe000c11580051a8215dc0ce8d8904be000c002819d1b12039432885911a82357c1d78c2f08c6222463380c91b6d118e00180050aee00b43a587450fee424484988910b7232146c585810a8a) (ReplayFast.packedGroup 6 0x1e3c285891c8f1f36bc3cf83310f1e308448a4469869612742348d8c984312d46cc934301e624242868c209b5f362c47e891d05e612d429791c5121236a62168d011b411a2e03d868a9b4b04a41a7834d099636864158b749b370bcc41cc30d1071366639f812927224d0c3f38d331ad213c468c89029b23016400c4d8d82520d3c1a68509093a204c4338d5c9b171e2c6c585091b1a0c34179891112120cdc41690352602369c1ee89029b1b1d943c74d8b8eca1e3c28884b5061a0bcc8e28839121203cc07c91470dd623ea6c4c6d7224936169b789029adb0d241a5891d121235a43a3842d1ac63f4424384e906ce0f8c3e84d6986fa24226b2c4f112051e3e47e878f1239357e28887870a7121ae360831301fe330a234c46910d63d32342c3290d0935761a7834b01f611aa6adc2fb21f53556092907f0e0d35460b385cf037d353634e80e09a97167c2084d49894652d26a0c225067534f6144828b24dd338e2588ce2985340c446d8c289a7308cc74c4d3782c6442269ac2fd27e134ce1a6834f102511a625f84bd0d7611a2696c5d707ad34a602f88bc9a4f13dc3b141df9ca2077a692cac11a21348e311905c9a4318843364d1d998a44da468c83310ae20ac46d830f0a0613bc4688cea91d71e1c4754cff8bfa33fa68cc50f1ba934560d68f269a2716042f780e09a1f17d43354d0b9eba137c9bf4d07823a04846e3420b8632082a2e6c5cd1d8d2fee3e191f6887b0bbc5fd42db85b613743bc4025810200921d7d263087a40341d78e0a9a070c248df4cff89e21ca267dc2f910ea181c8ed4cf789e612d429c4cf3860239b2677c0f326a133ae2778728992310b4254848a8e67345c3db436f909a0dbc6484417882e159428980bf085a12b4399906319d647a2399c4ad0dbe0c948a382111c2e0a3c16882e505ce1cca2b2c42d095a144c1c385648e67073c9df84050a8a172c39c445d89e622aa20bc5d90cd6105c25686d1017e10b42a3928708c1105e289841707c6486a20bc42d0a2612b424383870bb2105c2a287390e660ab43cd814c882f10b4256832b19be031c9418109020633cc10892790032060c16f81cf0a8a105c33f80e106de151c22944178a8a12b4289845d0da2105c67780e099e7337c963842d095a144c6754cef86de4742675d0632989339e27e876299c71e6c69b4ce185260a3c17547ad81aa01343d64009809a020400440498092344c2bf90110b3e0f142f185e5262215ba66ec065192d2ede2a6837085072edc0ed828299b32b0468647378d521cda66ac4fb0d421e4485e86190c1a1d7c39982cf0b863d1c0704ccf885e123a666c57b0af21d6a664c1ef03d20a42662c00d00160452660c12d02f62bd265ad1f5080d19ee33d8004995b136c66f45bd864a41d2268c77d09a216f2653cea9023637a20efc1df1c75327e177941a818b0c9406241eb800607aa207c503081d326609592dc98ff0e9c63f4c6b842e31aa3e5c0030f95325e0018f5292a713cc4a943f78efe0fda43bc4fb10ed164e2548592992b0bf49d2495789e6255a644c0370c65226e0d8889a8c4b13f4312470f8af61c3a2dfc7870b7d01262bf804892e30b544b84c8780063302120c2f5048132163a292b099030c948a7427b862209ea63ec311199d1186289846098f70bd4a144c7785de4ec2639c2ef2501134e19484d298df15e49a34c6b85f2484a201c29f0805319e2bc8c86849f000c1274c6586264b6a097cac1221604bc0968389128600641b690de98c314544784c5f847619fa62dc42d09561c9a62ac77d1a1131469c5882a8ec31dfc3b04c4b86461e2492e4c4788621152622ce1b0a491a163c086849887028495c4c3f8e8a505a61dc32d05d530be278943898533234102924091431af46674025804a228486e4bfb861a2fea41ac21d1069092e117824a984b0c148254c21885a4ca260fc8850f8640b241ac50b106a351a60ec63f2511197e2d8865f24813056279918a97f7413c6d84bd9828e04420d4c06d03512f4e2fa909e976b13cc25485110f1614e25cbc42d0dbe44925bbc33101512dd6179929c96e70bcc81f8836964341846b74b178a0a432a58ad45b10552c46251927295ff02f43ec4afda06a4942454c4a911512b8e28284a315c313bc2924adb885a12b488a4807838618fc4034ac9a1ce4e4255ec50515770be458f4ab99e463dac0ed8fc292c30be42ff841f03252566250927c92a712d48c54935894649f2468c76d0c96149a462cf1f1ece076472048ab8a1e22aa45cc029091d22d63c3914891571e6c29c48a989e634da453c4f3096e14e244ac7930da521de35093388913121c24486b501e6440a377c8d90f86399212cc259067517ce3758f2889a31b54367835b21790fde30683f70ef2133426c906705a217ca1fbc2cd05b2419c26885f287db0ffc85441b78dce1bba060c2fb07da030417084dd09ce2bd413481b700ca0fda2b5ced71d4e046c6f3453ba6862ed2060c0c10196441a060c53b063e41040e382fb03ee05bc43b856b01820842447c62b0f4121de02e910687db071c29d82fb063e0fb48d98af505d50fb601b853b063e478c0e383ec8abb21dc2ae93771dfd21de9cf8f1d108306846e9483b8a260df431b483998fa04da406c1cf1f891fd69f68d0110551f9610a88ce8fab125c29247d18dce)) (q (ReplayFast.packedGroup 6 0x4fd222ec4b708b923ce07991bc91df10c49a647798a2a13ec83382cd0ef11266249849891db1b7c39248e98d524dc2473c2ff0a911d6e27d815d0eb521de66a86190c1a21b636d86d101c120ee0e684da9027039c43b47ef885a50f23e4c30f1a8e2fec473479f8e8a11a23c7c5b102ae0692377c3290dc61dea2e0c43322e90b6e3a3877905b60b3464284e90bde419a265c3e30c2a2262244c0bd184d0b161b682c523410d3e2fe821d0e510d2646d8442836f0d240db890c869b145c1b0814285931bbca1c4083885a20ec1ee937f0106433a0dbc1b709261284251849711fe2454484842d0592362448e42c98a061d040db8497121210b42518915094223fc249834f069a144c1be912523d21ad436f80f311f60c5422188df11c2207444388f90d52361427688130592122224cd26f1ad5110e1be876b0d6a1e7a1a5c38929a50b0e1978442857f102c24842bd90ea0854a2441b7869224340db84ef12321d142768903058611a448442bb817e04ba0dbc349121a06dc2818741069e0d3415e82bb028a23f215ec349121a06dc28182bc8577126447441b7858624241a4890d069e0d2c1a6891d0a2a1f2447481290a0a06dc47e832305760afc48c87830eee38846bb847b1b3d0afe48e82c3121214540db88fd05760d2448687c911d214143c742bb8692243427788f1123106de1a4890d123a1f2447482c312120aec48882bf12321dfc83782cd07ee06dc2a442bf8a0a170215dc91d0f9223a41868349121a141415d852910f2221481887c3027202943e488e90692243449f88ef061a14143a382c312124824479821d06720afc26584ed025e240a15dc91d0f9223a416189090a2a0d24486841d083e240c47f883b014a0aec27584ab1ad91f2616189090a2a0d24486814511fa1f243f78911083a107c48188ff017a35a431b47ef865e0d2448687ef24b21a348bc882d122a246457e88f88f930d2448682c31212051447e8529110a1f0c3e487ef12211f260a288fd058624241a4890d017a1f6429488fb110a0c243e191f70f920cea3f7c68d259224646d588fa8f1f1cfc26545c182520d341a7873f09de204c43d8ae089970d3c1a6849982523882161c49901f603f407985c0857b0d3c1a68525058621e415f82bd099516de2778b21106d0b162db848e85870d3c1a68c4505860b147104499893223b22dbc431016112662db834b069e1404235886910fa21b43e1845f0f1e23f457089190fde247424c830f19b6245427686a1120638b48bf88ef23ee24423f7c50106960d3c235886910fa1e3c47e8ae1123223a443687c306761a346b289108f9308743e445b786960d3c280846b10da1fbc0948d5d026e4e4416285b709de247447e8919124b146447848ed86922432433c29f1a71170647488fb0a3602f42e043498692052c47e48298d6a0ee23c7c14511d116de1a7834b10cd126648e8d99121110f63c0887286931e3c47f83491b5d0ee62868c9086930c341dc83490a1e23b421e895f124a13cc29c878b0f2e25a44b284991b52256a21ec8ed07721e3c49685b7087a25ac2548029125d16de49685b7115220a22dbc78b0f2e247448c85b71b4124b625283b891db0d2448183b90b5e0c342528829125a47dc6a08e6516ea23bc47688f91232028431592ba925b0f7427a878f00520ee441787bf0e121ad48a5812f125a164a497c4f507ba0d2c252914b025e358c496c05f09c524962498349095224921dcc3b9122924a63578e2c877312dc2798d5f07722472492cd5d12b50ee61a483b9120524863c988a8877336bc1dc878f125620a21dcc14706921e3c27983b9124a248424d8929125700a4234cac1025e02e427143b987720d243c7802908d20bcc9c3890311f61b7c2c98ac1025e0e24271446989260ee428685390f2624621dcc78f1212126c47f434986922444234878b11520ee2429c37112ad0ee623483b90f1e21463c585111e8632dc29c90b30b46495a3fac2ef0fe911a6428846909e60ee43cb918a90a30d2448844998932362a234c147123a2464234850b11d111a627888e90e8236921dcc4a9077211a44b784931aba051c49748299aba2422234c5370952124c4848d5d1d8e23a221ec1471aba24aa1dcc493077212dc2548147125a366449443b9896e12a423443498f1e36bc21e8829092612dc2548349069635744a7896d083631742d789470772214442988db0f86490c6a0894102fe24da414cdaf07ce20a26aec5091aba42e4a6a443d923a10f46b2c21d04461f26479920911dd10f66d7878f11fe106c1f38829061a10f467f8918887b14443c788ff09260d241a584f70f0235941dc85af122a1f2491384b111f223ec21e89089acb0c34428885320621f0c65989091e0a40b447d4c158f263422414c8291206246460a878f11fe106c3c08793123a24542d7850f06920d2c23484a5085a0ee4680885090533594179878f06920d3447f89031b4e17f420d88289b5f051c474478f828e1e3c4744c7781fa31da6ccc30f1b15363615c91b69b170d3c1a585070d764d748f74d3386fa4bf2433cd3310ce11aa610c6810eaa17d4880478f8f1e12d46658c211239314e315909e984312d43c784f723161e3c3c984b50dee11a6484874108d224523c7c78f12a51bde94580a518a61ad437b479fa34e4c023c7c9191b16) (q (ReplayFast.packedGroup 6 0x423e2509488950f2a5420f8a869e3b00fc78e4e9787ba3a5a11ec00b047934e618a8d38810712ac041496f8f3a25ba664c003199115761a2855c9caf196472b42658c3a423a129c26504a50b1609582c49ab70c746ad4d218efe3482894c28f288d35b61828d6c99bb1dfc88f48dd993a33720f8c1b111b906ee0d881f0809306ec02448a186222282348c3010d21447618286210ec5446e34c86ab08c14466506841f143d2f565ea841f17e12986185830d14c1445e20e84191425023604681d2a22b0bc46225111861227d2886c03b01a1440e27791029a1f343c164510b861a4402884c2f3188944161798a22a2070bcc880c4a31889126628288df0fce21ec6769391191a149435a80f3014a1262436c4b310d943ee18d90faa1fb107450250fba06243d686f8138a1db2eec5de8b111719439e95290df814a4a2a436c42d0a260df42eb9125079e0d9c814886ca1b317f4a1c50d589da2722866c2f11365432652189a7137e27ec4f492cb02c60aac11983012631430e4d389bf0d9e27ea6aac9550d02039c6aa50bb98523e1285ccf61036206cc14380d11c6219aa85bc0a503cd386e1798e1aa0ff0c2c83f50aba1563a6a3dbc09d03f639a43db501d885a12b47f74cd3a03a334a855c0bd21531f640f350a18a3e1ea4439509390f2206c4f5831113b24a5c4435091984e03cc9498126a11b0c4491f507f842a181c675506f894644ea836c219067541864e889cf1352414e1118d48a09f270c98589c08b5716ac504504b9412281c92889d8a01f403c5054877895a21dc85e47e585e21f9215ec2f3057940fe0bd81fca03b0df405e8410a01f27ac503900b894624062818900a0133f143184b33966617f459a4fef8a263f6e74e8fdb29a53fa6019803112aa4bba0cfc19f1e251246721851318f2443414484909af318fc6bc4fdb9d3a52027e2c74b26f5367e070860b1b3d33d67348cf503f13d560d0819b1ea93a660e3818d1d320a1a7e1c1910b4219a27dcc65720253e0e337866d082215e41be83870bc92d2625084a316913e060af81f69d6f3adc776811b1c153dde145915c967f432c59f4f53a1962e6a11ec00d02ca08f27a6c05b20f9223e311888e849f093c0fb4f4b8e8a13ec8a54d8b9eb2040c1a683e51b153cc62bc93b29e4f13348a84f23a4a22692755ceab0dca1bb42b74eaba2ba0a641c38eaa9d533aa44e84f1da08e11443b14ec394da494455a4ea993a620dc4e0443388663aa2755c23b0add3aa63728c5e9d4f14548408e9d26353a663a4861712e13a5e30b8f5c95fb2bf476f4e6d8a9a4362735cf831cae4024328900e9caf193432b900a8ff304b43fc4e5182c646248264e439d3a49240c78f45225939062ab846091db03cc4764e3b9642185a272c4e5260200a2719c10502be338233ec67d090e122c1c4907c9c5f0edc1d58df4925f0aac4974e2d8cde19b4704c5c3078d257e155895e9bd3168c2ce83d49bab03b49bf4063885a121c03191469b8f128c5fc45658aca15ba6dec4ef141136ee3be91489b6f188485e46938eba1a4c2b785c30cd136d61798a429b5f40c494a8c8c9b5300d48234da5860a13ec21685130dc21b9c30584cb02ba1d8a6d0c12d26b5367e0e581fc98771d1c0e38c3a9b3307f40fd803d02bd315e2828c568c5304340828018847b08f42ab81948c2f18a430b80e084a7000c1294d97a4d231fc8f08fce8ee307dc16f877112a9362e084836102be023a6c4c11f1f591b6e1c386db091936168fa834108a507fe0e581fe9aef10cc33f4d6d8c4241526b4c4ab08853596259844284f71af413d4d63870a0f426aec1f703f615e48aa4d398d7a44148d24d3782c641340fd8757231134d61ff8c409a5b1ad44964c83a50a21e257ec11b1d55249e25a83d0914b0dfc83648a387c6057242ec1870add1b5617789de8c371df430d86d518811db62768a1a8c17189c30546fd8d024a5c38346cf854a1a8c6cb46cd83060cb42ec87850cd21dd436783c68c8b17643c28c831e861b3c1e386688adb15447a5415191b615b4a5c876d0dfa19cc2cb85eb0c8a228c4528afd10ba054449382770d99348e51487cd13690b163a3851d0589223688d888c99af40d44a34ccf89fe2a8c65bc78d24a932463da854a990b13bc293906110e93086515946b145d2fee3798f468e6b176439a468f8d1e22dc4114b218e9242823d6c749199d06de0db87ac801306dc00447b9836e1ee22a5c1b70a952bf60db918e904706dc41147b5836e1ed2247c439091d2b8617e88f892df2ca418f82fd0c46071c6918d35278619c24b6c029081525ae86589f092d30ca43c5906e92cb0d9425c8d2c822b478c822811492bf176484e4947928e28aa4adc2f7163d253e3ce913c8bf730843a94007836e0be443c887b11b640d49208ced0e421d5433985970ada17ec00349038f0a240a4a3c83713bd25062778cd715c5198e2d88662926f4b3c392492f8bb234dc39d492da862432a48ec77d20dd198620f86608a570c3c10e852a9233343c02247bd8f7a20da48ac2a90181244632694ae921b175c45e4909843a0cea481cf430d9e320c1e3856f0b96199a47fd3170add09de18d8741025240c446d827710411cce0ba917d0e6509161798245235123f616893f491a3234499f48fb8fce237c67693910d6a03cc39248f98f3a) (ReplayFast.packedGroup 6 0x21ec8189035070e2da443a90cb15f62b845a0438789da1414293887920621e740b6834ba5ae270a0b6c31d05464fd4167928482cf42ac01c8c4b09da05b41a581670a4609cc0a2838682cf124c2768505062e149c43c9031026e03cc0b38513228e1b7c28284a11ea5059e282852702ce21e21a5cc4b06960f64291c14509422a421ecc79d0632355c7c2866f040a176489c434b8926141418b852710f240c409b80f3085a144c1a586db09161b7c0cb416d8072407485580e500721b7c0a2816d07b20514625889687b300e436f84ed28fe03cc56d416d85460c74294887b206a13b43ce8ae1068e0b3c14c80f328fe2d2201cd0ab007229b485584ed07b200e4282852710f24cac291410da06a124201cc10d007205b41ec4b49931a21d44bb41d38b9e19c2086c52910f640d401c90ab07b2039427689731d5205144b98f050a5221ec81a84ed03a6263408685531627312402241d39e0a10b418e82750a5221ec5898c7105fa074c1a34b138a5242ec43c403987b213b4855878d0072532c281852710f2148c536c145093d148ea65816789261fba086cab50a462ada01cd0ab01ca0f64086803902ce19d60a2878d131d148e41b8a6c8073059c2918039019a079a291c5230c3b05144c64523828a154c48c92611c86171c0cb416782ce2f7a246c87b206a3aa211dd27d13f5059e2768317216e315a086d0ab07b21e342768145021a124c5a494cb085a140c18c8b130a4e1ad443c849f20624e4468080f3257e1232086c523215605141ec878d01ca04340b3823b131e132e14d831d09da33c435a91bd23b2155c2a68039019a118211dc52910f640d40a2878d131a3b0c0a2855324c24a3448c4167821a148c294887b21560f643c680e509da51fc079816704762904521903524a227a211dc52910f231e43ac4167863a0a6c119806f00ae00e2086c5230a5221ec81a90ab028a0c741ec878d01ca13b4150816705c2263443a86750d0225dc17e8ec3005233c435a823b021a33048948e331aee48cc03a8165050206fa11dc29905be08e411d8187030a132a170c1450f1a263c18e82a109da33c435a91bd030a0414289803900ea0334874801882cf42ac07283d90a4613b4a3f80f30a520a8443d831d0f1a0b842898c711d5635440b3861d1a9d31c681a8a4310ea26fa170d0ab06860f6429184ed062e315c052852910f20a8418e802918524a1417090b88a4742ac0a283d90f1a42ac1a289d512f214a443d903510f242ac18e80e509da4a141198ea889970f1c81f43d987b2132c72143d9a15613b42918f0507b214a443d9035099605140728973112e1244a3f80f30a2631c463c8f7698e303cc4b9831d068e0b3c03780130016015c0788afd95fa37c2265d0ab0a4613b4265849307b210b41918f051d4d132e85584cb0a2a148c7a044cba156148c0a28897099613b45ef831718ae3e14102901497bf13b4556d27d1385132e294887b206a21e485580e5063a3c149ef82a112e60b3c17e84910a9e051444b92851ede3f1c2658b32912f453c4c747dd8d6203bc9be46758ea6154e17b897a8a4742ac28f80e50f420c8c28a92c924c24202265d03510ea085c51d449189da3aa2215c51525921dec638912e82db05b4930819681cb42ac072879905fe13ec833875f0c1a186434c80e102db19bc93085c725190396855912301ca44b427690ab02da0fcc1ecc14507b10fce20c841d09462f7a1ecd4cb0926140c29388790fde2d24139838789422a2a0b6c0e5222e13b40b690ab028a0e1c4e789890a06149443c8c291f0a0d147b04387828a0bfc06c914e867f09ac2fa80af03d5036627682730a06149443c90310e82117c0948aef19de4e446468387009a02946b583d9067e0364710433f89f613b4292887b10aa0f641f18e2102ba19d43b1842b0bea1f7444b83f282db44b44ea816d1479074e24882a113f505b689680e51ad213ec85582ff02da363c833875f1e961a646898f85202a19442d0900c82db42ac89680e5155a35a419f834509f6051428982ff09da49844c78317254a148c05290b701e6104c20884cb09ce0f8c1f2838708f6074c0ae829916421d8c63c823908c200642bc816d00ea154a892c0ef0031132e052842d09f6144c26590b708220e1c23d815d05321d8c11d860a955b44b44ea912d01ca35a421684fb0e8a2ab26b4c419083a2f8a556cd7b0a2644bc2058135a902534a072c0e5224642aa072d0ab05fe04d43cc8aad092613ec2169067224a183407285c58b8a19ba556c4ed225a2ab41be91430a06149443c87591ad20c644bc4d698a06149443c88db1ad1450e8a189d4955b0514855475991b640c4289875927222ab46764cef8a06149c43c90310a261d645779391155b137c6774135a156051409a9149083a4554556928aa293140c0a284ed0a4e21e487d9148955b0294556831906362992556c4930a06110c47284a30fda32345565155883a140c0a284ed0a4a21e446d90fb14ca454618c8d68a29f13b48a4c98904e625e2606c4ab200d04d68558145225a13b409a841d181a2ac45b1913b894644ea09ad0ab028a44b41be851309da27548a18493082247a405280f3026a263a8a1c4ed131e44ee18b90e6a26340548988f84a273222c7425131840a19bc74285db111544be8028f7d040a3a02896cc612155)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ac14d938a8967071c18f9409047627a424cc29b01810b8601c93d71482262c4dd831b05c10afea0493a88277144c1be9301251642cc26f80a502760afa221c601239d0f6607c86a6811b13ec7a58fc501190396a398c611449018e69887cc807300e44e480390886018c8558a25124a51ca031c063007242ac0a2898280c742ac0318c4b088600e45124063a15600e4072844307b20c5c28281450a26018c2498dc70946423c3a3832306fa10b44788c5b090e2fdc07986b50dd61b84373813722562e843f3892d206a2dfc3e68b23251602d405c8f4d001e33042b883670d621162031d27d00c6110c8558513007212645d288f1174512668558039088628946d18a2280c71414292887b28fe00e424c89ef206a49440798443007242ac51286eb00c5126601c8a2087b314145fa8c4b17e2128c292927d28fe21ec5cf80f3206a368c37583d917e5110e85581450072260c0728039143e1564472885708860e1c2944443883e05b21ecc72524a22df2072c039139242ac995803901ca2892142d12328e5039607283d92155039607290ab028a00e42218983093213ac289947314421d1417f90eb24961d7c2168c5d0bea18340ae911b13de02bc37682bf01120c74142834689331e64a394443828a260c221926b211d110e9c280a50a8e288c17f879922361d7a072d0ab007203941ecc79d24c219bc2ec928c870f12840b6d26b1419059e28193850a4a029443c841102da3a72072c145130613bc24c9035063228842518c5d24a232bc8da86b501e627bc031c72513b900e60318039083a106407290ab02ce0e1c5a38b6106fa21d40a288cd11ae29943ac885716c62b8c6258b5e870f039403181670072107420c84ed21560f640a28387181e2f845578c4b2276302a1c3c145083a10642768875119a235c81888570aca312c5f1838715610f660b380630072107420c80e521560c640a288970a0613b417c88750c0e233481a804511b6126424984431515059e85584b30cfa12cc855806300721064072814502ce1e741ab8b4b14be1b6a0b3c14503aa13b41ec8499063640d4170867502cd12ce85580630072106407284b326561ddc3ce85ca8eef4cac3bb814509da21d446688d72062215c480898f070f141418b8139026e149405280f3070d24065488ae317cd12ce8558063007210640728319028a12cc3ce86db06ae285a36dc50309da21d4466903511b612646b289808967051418c84ed09660b8628184ed05f221d430388cd206a011446d84990926110c24f40638072107417089cf05c242ac031867da6562752031d0ab00720b8433e814500c519f633e83d88ceb19d45a5467d883213b418d89d10cea271a170c039083a42ac170867d189628f417080390db642aa44bcbe124d62aba36dc145083a262420e84190da349ac509467d85c200e48558565828a10744c48317222e10742b284a31471159627690e685c300e407290ab05c215943ce8c4b0832172e1ab8a188acb42ac0a290ab01ca00e41708063a15600e436d806312ee124c289879d15c219bc2e5856526221b4434a867d1aed018e20c806310da26c2031c4930a261e74570835713da03e489386b5228e018c716907d277d1b6e281879d083213b4292887920620d5c4d8898115c24b5c4f642e1883213b417086db0eef4cac52146db828a12ca33ac4a321cd12ce33a84b324d6128c5f24675931a0c648738a1685c30b840a286db094619d236dd32b131e4cac20c84ed062e4a94052928b143119d69958a4085c30b840a284a313161064265d26b14290b8620c814509da140c292887b206a21e446d84cb234a494433a897d12f60b844b946758a06149443c903119e21ad4a3f8c8d01e6029494589ed0e4a276a265ca1521f6262a259c4a31565123625189ba82cf2d9443a8af8821b26ec48089ac807300e40b383d9215500e6855810d1896059c01c8145096613b424685270a06263a246c87911b6263c2818319088504360b390ab021a0514215c4a3131504360b3810d007242ac2468323095610aa246c145112d0d264c685531b4e26220b3c0390692059c27685050a4e21e4818848d09662e5a1a4c16709da1414293887920620d24265452386fa1d62265c505091b432c4e1434982ce043407290ab2592147c3d089730a45059e0b38038821b00e407290ab069204341ec4349a15600e41a4879d22610d2685580e500720434276848d0692051426584930cea10b41918ea689970c740a286750a2a1e34265467589462ad21a4c4930a060c64293834910f1123685580e50072043424686751819132e3758776891b00e4281852910f2236c8a842e185c2132a086c10d06971e741ab410d821a059c1a5932b09462d9a1a5c10d02ce13b4282852710f240c41a5850509462cfa1a5c87911b633b435a9031272203cc392848c821b0d2c0b3810d13aa1e347828bde821b059c5ef84ed0a0a149c43c88db19da1ad4818939101e6059c43d872502190e1e2499382869712cc3ce900682cf13b4282852710f240c418b90f4807300e4855816707b100e6855803902ce312c4ea8167070e13b4282852710f240c41a5438789da1414293887911b633b435a9031272203cc85580e50072059c1c387250a4714144e789d312b627021c3c38707b305144bc4387989613b4282852710f2) (ReplayFast.packedGroup 6 0x6be2eb81ae867b4b445828109866e042419d423d80c608f40b68cd3144908f601c8063000e08f40b680bb0fb227fc51089ef13660bc48d2833d27d90e1e17893ec847b00e496f816d800e3a6a072c7950875001e0a2806301ca001c6258a24800f018c4c1803900c6001c072816d0dc244620b6c16d050a140c29388792062432c4f7416d850a140c151938b10f20e1c29240e5807202fc0b6800700c6039454a8a9b22421e0c88386e11532294c543849e81cb018c0b68039000e08f4251806301ca49f401c89ef0be6289211ec0bf17f22a5c89091070a0a1b845ea8bf917e241a438d8b2282db00e40038063047a260c0038063143e107c031816c847b260c11e8a2118ba27ba11ec17f1442128c294887910fe4e2c11e87fd0536287c4ee89b3133608843c746758f3a0c7c92d88fd1515001e33a8063000e00e43038a24800f00e43d7800719be41e433782d11e324e92003c9450f5e00e432380630eb2001a4a2c0390b961ebe0a287990072191c03187af000f51cc1018a73128a51cc2818a211366128c62e80070a4929ce54b8b1114e525160e394730a060c7ca0488790a4a128c51047af93061e64a3985031442128c2928a9110f1132e0ab81e0800f2e8c4a28006847b48bc4c1410d818e4912084c2232221018e0848063007202ec3d7410980c600e419580bb0fb24cdc265810d15b64b7c084841d2222232c20e89b90886354c51d41098072018c2658adb25be043419580bb266e1f64084823d11971d1428b812b085a12b427d86a109d21c4c229918d0b06509211ec4ed047a27ec51e8d03148508f65998b0b11962cd2084c32b01764cdc07987d909da140c187852710f2221440d87c3157627d48fb89ac82074cdc081810902f61f64095823c95b7132c031814521fa018c0a28a0b0072018c08692df028a02ec3ec84ed0a06149c43c887d10361f8c4f58315157a282437089fd09420cac05d933701e6051483c82df04f2049c092822f00da039c4ec899705563cda55ecc85135d04362658063007202ec0a287d9157a2b6c086841d147a13b44dc82f115f228e256dc03925be018a11ec305187e07dc11e8d8a957b13b4807841d17262f3c5888bd095770c3c13c82b927d9132e01c841709952ace03d80d08997018c01c832b01764cdc08481030fb213b456d8afb1566043420c84cb15764a0c50c4abb85e213b457c92831429132e19580bb266e03cc3ec8abd09960ae44d68d3913750436276810d05e22c6455d8a4096330bc4276850323e504364df89bb09460432559c03900c602ec0a287d909da2acc8074afb82f635b256dc063007202ec0a287d90a3e1e9496f8ada95f3140c187910095b741e492381cf0cde19b42e78634957b132c281830f22024a0c58c4abba0de0c244fd4ab388321b84876449f8f9a235c42b849f0a512abe15393a495230d149c548e78f324d04473818d03060ac2545c917248d127e370849e94db170c337406380c63a6a532c2f11355297e4d6887513f11a4614f8690921f0bcc4c648978a2a495236dc41d25211b464d789970442281206cc2211551018e06c80630072297c4878c4b112e0c7c36882df2246141451d8cf910f240c436d90cb13f1297e33a80d8921f448c4c64897a246290a3acc2ff274a148629081b30cdd148605f8f8289971b8458e41b985fe4e9418f81c70eba30943108759274206e433840d980c600e426580d91312262c4c683f32726263a1f9c4a3083a13b4281900b0a4225f443f87c1017e16f44bb86010cc605fc4ba40d98996018c01c84ed01b2225c1f98505121e368c4df8a3d1482180420e8cf910fe1f044adc663126b05fc4d346638442198a487d2c9148524060bf89a4912f13b401c867d07e70fcc44b84a318c208ea44bc4ed147227dc20e890e87e727e449a8a3e81b31414265806300720c7c28f86d107e60b440e388792062432c44b890113ee03644fa4901a71606340e7834511cd225e3b289f9137a153c51d87a102fe110c4d282211f291dde8f18f570bea40840bd80b7042119f605f85bc81b3107425180d887e7141427685250a4e49ac1f944cb8072181c03184ed0996263c4c5898d094649cc17f879912fa25cc2a993df12f625dc4ba944302ae001420c86e11301132e01c860700c613b42658a411486128c17f8799047625cc2a993df13d226fc4d3944302ae001420c86e11431132e282806309da19f429284a10946132a33ec0390a0a0c7c43c90312812432c16881cf0cfa27e43cc93a526820ac40c185488cfb00e443c9031191a02940bf867d27151d663108f568dc302fc945467d868a3e0a2a9c5bd019635b2031c67d00c600e462586e1131e2624281841d163e1c6c2a9891512ed1b8662585050dc21d6481890cb0eee0a8c9c58a3d157626fa3bbc9f5157626b23acc879119a33e443a89b88dc31414625831f038e24543688a3d12b627a2368c50509da502443c8cf90a4a128436846db85464a1233ec0630ceb105c01c42e185a2496a031c0390cea0b8433e84a324121b6c4c48977083a018a36dc4a309da2b8c93e887b206a21d496489ac8cfb482451c898b157a26ea33ac03905c2181e28a8cb68b9702fc0bf8f8285c300e417093d7017e4a2c2b2898f12ee260428184191909159625184ed15c649f443c887b206a21d492889bf135a)) (q (ReplayFast.packedGroup 6 0x6bc276849719b622143e187590966125c66d887911b6156451d41af892e06ba1aac5f90a0613b4415883311b6215ca5c8cdb19f21ad42498ecb053e1cda0a8c4190286001c0a883550c0713b424b8d710d960c3c281910913f106be27681ae86ab13b40a884971ae21aec3ac84ed19b622143e1835509670c3c19b82f313a64b7c4c64355846613b466d88850f86080c83681af147e0a7c9188355096634fa1aaca4d017a4cca0d7c30f23d9054627681af06aa17e4415882d1066215c66d849311b652e435a84ed0c0628ac3638647033205449238b5482a30c3c281903505e6354c9f2815125be272a1aac4ed0bf220ac41988db10ae52e466d84930d6a13b43018a2b06aa1b1e4af899c86ab13b43018a2b09420c3c10c8a2d19d60d545074603861e140c251910324e62e9a0d7c4ed0bf220ac41988db10ae52e466d86b5092612842518a2b035e283a2fcc30f066e149e1798a2c89671a5c42e44198286001c20c84b30a4e17e4301468f89da1faa301c4ed092e35c43658cdb110a1f0c4eb89e3083a09cc6a089c102fe26522fcc4ed092e35c435d89e51b6e13b424b8cdb110a1f0c1878a65066d149e4ef84b3861e140c27682ef28063114419849710ae33e451494031056236ca5c86b50a060c3c27682ef188a124c66a84ed0a060bbc1878c45092e2be451544198286001c20c84ed092e336c44287c32806279c276849719b622143e1940310f640d46b886c70d861aec17980450ea617e430188f70d1d0b1e177821f02ae4e6c16382468833149c25984ed0daa2be451585270832277c1878a2d141e0d5416447eb861e4702293c50309da149c44287c32806277a3c7c6a310cd1b46365920c8c931c9449c806120764dd22aac8270d464d221f9c49727cd078e11081e28287050c1f985551415159614f86a324624e541ba84db237915562768007028a2a8c51784970a4a21e443f90310f8228f44c7841d23a608f46a1823b056e27540528b1f14864fdc2de8a41137e18044ad44cb84363d821f9c14309da001c28f850307e6053450084970a4a21e446d8ce913d613b428184970a4a21fc3e0812b064e281420e8273138a02ec2b289af157a180450487450c92281c2658303046636e414f855522e207349cb8cac8997149443d880113b241e40e0817f135e0bd44cb86d109951926331817f132d159620e84ed04e641d44e243f38a0613b40a28565092e149443c88db0f5e13b42818759131210741398979017e16f44bb8c85131a0fcc9fb898a8acb051428184ed1452261420e8cf904e62bbc43c887b13961ad48189035063e22fc9c890cb281226d469180f313e205fc1688a2d0e4a2a444ce87eb13bd045603081148aa713b44f880f90c9212ce20e8a28867b33a452e92f514f1059e05c807301a1050e276800702ce050c33a8bc9141628043c784970176149443c887b11b640d467489eb25be26bc43a8a090f22337c208818d06ae53420a1c16709da001c19e8bc9178e282c5008a070f1e149435d9273065602ec43d887d13d640d43df907520f205fc2d582df05a206340c593350e0e16a4340866b06b612cc9a48289215a050c26b867e8967265c4d789d9056a48a40ab8aa9012a210219ec14509da0cf4517898f1482125c8e98d6f04760adc160887b102e12cc4df856514860bfc3cc897327be27a44d38157245512ce6b788790476154c25985b714850cf655184ed27ae0cf424b87590a4a262c4bb887b10fa1aec81a87bf10ea26343cc93350ee316a4337433d863e13b44c28a2b0aca317418d84a3145a27c495282ff0f320294108818d039e15220b3c4ed000e0cf40b381451792282c50089c5092e33c429286cb10f627ac81a83270a3602f4209814308220f94080810709b624343b887910cdd1dc65058a0910ea26bc0bd89190cde034417682f7006200cc3b889d88be727e464289ac82cf13b4551878f02ce17cc24b84030a4a21e446d8a530f5f1d64674897c8f1f282c500875912fd17ce55184ed02ce125c292887910f6236c81a85f309da33a43ac898d12fa21d457089768eb30c6c8e941678f3a13b44c28a2f1396059c2508357141d1c6e85e8cd50c3218341ba440385fe23e219ec4ed000e0cf43ac84a30e360514505840314011c6e3ac89450e36128c551852510f2236c3c7934325ea25e23c7c9851402272c9c2879905fe02949ef93328eb31d6447e433d89da001c19e89450eb2128c3c787ae928b2a8c47e84a30a4a21e446d894514a708ec4c74945a4e6270c97a89f091fb2744515823d13151e3e28192730a4a21e446d878f25ea051459c478f828a2e3a201c40313890cf62768007067a1e3c3d7c14514151e3e28187590946149443c88db028a280497a89c48eb30514503433d89da001c19e871b945e17ce4ea823d131d0cf619e898512f2105e4c5849d08071aec678433d8636474c5168a2b1402272c57184a319e251fc43d86b501e640d43928946847b0c5c8e9416d88060ba43484063861e0c3454d4039861a417a003c23d0072018c20b800702da0cac05d87d9143e41d486689b3067a20b481a85f30f9a28946dd8a228be7018c01c841702da02ec003832b266e41d450f89b3044608f446888cb1445127e3a28325038e0c14348843b8ff203c2003c063000e27fa20bc039082e08f21aac5f506a9) (q (ReplayFast.packedGroup 6 0x198c2d78125024e165407590ee899703cc4e29093052e3c8213ac51f04ea05321a4c4ed1402140424b852510f640d42d54275835e050c49284ed000e050c99584cb092e1404292887f0f8221ec81a834923a608f493e82b708324f2413a841d163e17cc51f89bd13ce05fc22186631e45132e4928387930a28a42828cf910f640d46918a2c84eb40d451d89e324a228e20d7c1af04ea0e1c0a18e9b065e04ac3a380070996045605d8115184d132e0a191ad1d350e1e0a281432412050c1918301070e0d1c15392ea870f0e1c24884cb12fa03f40038113068a3b5c20e898889234cac0a14387828a050c003932b0aa6261213ac1af0286001c13a84ed14020e1c24b89eb24fa4b7c4bf4387870e2802231c77d27710e1e27691ad08c509d613a81af09da001c0a18387265617e43c18145022612444c4841d12fa03f477645f9800e050c1c3932b099605141a4c4ed092e1404292887b206a0d22265c4ed0923125c11e8aac870f4cac2a98145130906be0a187470a3e06bc1198387093232640a64387870e06bc003849114010b0e6dc856503920b0a12fc233053a097a161c2330d5e0b0c13844918286132c248938e8997132c18087470a3e17e46dc8565039208cc161930d04d117e62768462858703bc07684db058515961808329046604ac919817107fe3c8212fcd3f030e097a265c32922f10e1e0d7838709da125c280852510f640d414d82330286005460c8145096625e44c4898d083a17f4265874f240625d2259c4ed0a02474c11e82b70833274c58f89ce870f06bc14d8143000e0d5460c814509660e1c2828418896713b400389cb1456128c259947f130912ce0038a2b0946050c19480f3237a1ad44e5887d0f7e08cc27688fd14521c1c20e84cb0d0234fc4ce41af835e09d69048142835f050c00381af04ea13b428084970a4a21ec81a81af0a3a051425992e3244e1e144ec8a0527f62822259c1af092e13b4280852510f640d40a2904b09da140424b852510fa1efc50384b30d021c1c35a91aa89670c1427d87630923189c30a84d284eb051450041af89da06bc231835504e9118e4bf823d138909d613a8463083a4cac4c4446389da140424b852510f6262c17e903512f2118c1a489890f064f7c4ba821b1f09118e17e878d08c645644c644638b6e25ea13ac4ed0a02125c292823d10f640d413a8490835f06bc1c384ff0a0a2a0c99593d508332a7436d8a9e870f13b42928cf9070e0d544818bc486ab0bf41aa4387978e4cac76541af90f640d450082fd035e0d563c493f4835f06bc13ac78325b106be51684ed128d054624b8c44828705440a184ed000e06bc13a8a2f13f626fc28084970612445213ac0070286054427681af145e140424b8525110a1f0c4df87e513aa244c49a41af89da06bc5178501092e149443c888510361f0c4fd830901fa48b496841af89da06bc1198a2f0a02125c29288792062535413a83550e8a263c64c89d486ab13b428084970a4a21e481894d504ea21ec81a8233131e27545218c9905e61d542fa897084eb149444287c310fa1efc3f18233060209d40ea906d06aa1d144c789a721860c9c6dc8163053a34fc6aa8a4086ab149444287c320da0c2c43d9035047e075452190c9220629020e7c233064e04ac61f81c9060248cc2b241af945e06bc2768501092e14944ea88792062535496f898e835f13b41858a2f0a02125c29288850f8639944f44151828606bc0a8841909da125c66d88850f8635c436581cf070e26b20e7c4ed092e336c44287c3061e118c0e787e523ee4d5c4e7821f02fe26820e7c23309da125c6b886b50eb212cc0e7874506060d54351829f272a25dc4d48d83107636e2259c4ed092e336c43c88db0ab226e2231c4ed092e336c44287c310f640d41878d710d7612cc3f2935710ea087c2fc8463134605fc4e845f99202274a259c1cf08c60d5627684971ae21aec4dd41cf892e435c34741af82a210640a18007035e140c0e7883310ae33e451484ed039e20cc42b8cdb0946124c41588db29721ad41aa89cb1456257c923435589da073c419885719b6124c41588db29721ad424f8cd51841073e1c389b4835f10640a180070a0606bc1aa830f136a47dc51441af89da073c0d784b3061e272c0bf89b5233e26720d7c1cf09da06bc259c82b1066236c42b94b919b61ad424984a319aa28aa231c79110e5073e187850309da435c57c849f13960c942fc8c451056124c46d94b90d6a28ac14f80bf24b6062c20881cf121a118c39c449f936a41fc51641af8fca26d20a8c4190286001c0a881af093e13b424b8d710d96336c43c88db0966270c0e390790f5d12ce27684971ae21b2c66d949710f2236c2ac89f4893f525c28184ed1452107467c827310f2272c81892df12d626120d7c1510832050c003949709da06bc24b8cdb110a1f0c43c88db1ae21aec119874506020cc425986030ab2428435186cf053e1e3c9ca849f1325180e19890a10d9e2682259d06d1a82273c3488a38835f525c281835509da180c25181af096626740bf86cf16a506be119850320da06bc472885719f22bac357917a8c07336c43c88db035e12cc4ce817f139512ce6a08a28835f156451441518286001c0a881af0c06140c2fc83559066215c67c8a28835f106428f8143066205443d3800706aa) (ReplayFast.packedGroup 6 0x16ac14d85cd1446260c3e6823d136612644e445cd85f651cc50f89830f1a4e9411e89c88b5751cc00380c3050a286c063887b206a16ac14280c3144617e43e68a2106aa26ca2d5ca1f0bf21e3488f8a208663051454942858186289414280c3000e286c4f78315892e140c18a86cb0be612fc657428589da173414285ab0e8a0cc4061864502560c9c0f58327092e140c061864d09d627fc50f89dd0d42500c17788330a56215c86a8529017644647ac915309721c4a326c0c7110a1f0c4ff940313b9191624b85030c8a1e3c073898301f60c6c3534645930627fc7e689dc8b9b0a142d583310186147c3d4887313fe288473189dc83d70c0c1198db9053e4e3c35785f104d607ac842456589f61abc9cc4285828a030c2768565050a17322d5d473000e030c1988a1b018e21ec24b85ab144640d450f864513fd16ae0a285aa8c8b0c3c46894390c9a1b72301c3130d82330a2f9cce901fa1b42207c4a30f790cc606180070be60cc425e876d28e62894187860310e6525c3c890cd14424a3c2074603861e2774a01926d1cc620ac4f78a2111b61e4485e86a10ed61ad46688a6d06b50cc62f980c3000e180c50d8a25092e031c1878d71110a1aec36587c3144227bc732879113ba4b0c1984603a20a286c5128501092e0c3c62245f3818617cc0a289fe8bf3288c2db89dc8be713b406185f30aca0a144ff45f389da030c51285cd94424d0c4c145ab89da030ca398565818e21e481889830dea2892276c0070186286a259c0bb06ae4af220ec2fd27e90e1e07e80fb14dd0d261fb92551a6a133430c8ccd0cd1045e1fb90590c421d7408b838707fd0cc618186a319360a7c11986190c1a4d241ba8734835f03f4360888682870bfc27d924b0ebe18342e2815c818f14043ea40c3835e050c276800701860cc4063877d09a2448488f834905e2107428084970a4a22143e187e525a2270a20ec2f109da28a420e82230f9e3b1c4c24349936a26e44d489ad0a02125c10e8c1f0a49031e19880c3035e050c2768007069212cc28084970a4a21e4442903110ca1f0ca6a87e50aca1a3406389cf083a41822b2c7e512f24a8419d8223131112ce17884ed145615943468a29083a414a1a4c4ed136a26ec6b78879110a40c440d87c329aa0cec4bb868d1372107410e8d4120c2264466f8f2902fe03cc35a827f1359031e66f8f29018e03cc1a44331818606bc0a184ed000e435c25983310a02125c292887910f6221481890350f8653545a492d114be1b64790449f843a26e2198d0d70662147c24f89cb136a28b443a88d90f864b4472f847913e112ce06181af21ae050c27680070b560cbc2e68501092e149443d8885206a1f0c9688a5f0be6122425945f386161f9488089ba8b9b0cc428f91810d6a13b424f89cb145628b489084a30d061eac8bc89de8b57435c27685650a02125c292887910f640c481a94d5169115964c28a2b0a0a442a259d48f1351122628e90af01760a5c61340c3835e050c00380c308c613b42b284970a02149444287c310fa1f8c43c881b0b5610746a0848902560cbc8b485cd0966413c05e8c2701e6041c080812702f64a4a2e6cd41061608747328d49205a27dc4f2825f134516ae2b284ed092e1404292887920625354690898902560cbc8b489cf092e140429288850f8621e440d830b20da39942d582b91472278c4d091b704be27d22d5c30b1cca41b488092d115e62e2c12f8bb08acb0cc428f8565123a0cbc0a64565a41215944e5841d043a352451545659a4228a2259c9d11326097c20c89c284bf0c1412f4419861236349684115865e04ac3a3811484bf08cc919825e870f15ec33840c3835e050c276800701860e1c5168501092e149443c903129aa10644e99169131910662768501092e149444287c3121228ea1c3c007028606bc06184ed05e612cc2808497163e149443c887b110a40c481a87c329aa4f946d586810b9a10641c3898922d2159459e441985e60cc428f87ab224216ac20c45cd89da140424b8525110a1f0c43c903129aa0bcc58f898922d2273c1858e6513c512ce0a18007035e030c90484b3139616ae1859456896713b4416903521b228a2061c4ed018628b428084970a4a21e481894d5096617344c644b389da140424b852510f240c4a6a88850f8626348b489d30966279a061c4ed0b56140424b852510f2221481887c329aa36ac2f9827525a619140618a4520da29722f9c3310a3e17cc90484ed0a02125c29288850f8621ec81a8ea90616440c73289e48b570cc428f9209120616ac2f9c5cd029916ae17984ed13960c2c19b8cd7105915960958cf3053e15948c44553910a1f0c4fc930b13cd12ce1858e6489130cc474d43878a4a0c2c70d42758f0a1b340619234835f050c00381af04ea28042768501092e149443c8865091203cc1c3449182fe27121c3c0bd06923c8213ace9b035f05140a18275035e0e1c9908143092212ca265c789227912ce27684970a02149443d903510f221948188b4901f6350c05284cb09650e1e13a81af02864c840a1800726560e1a265c3491e510fce07383f28693104435a837308e109d60d7814309da001c13a81450692280428084970a4a21e443f887d10ca1f043f187bf13b226bc3468a05083a180405e8c2701e6132c8908f290efa1ad45038471266a)))) (q (q (ReplayFast.packedGroup 6 0x1a451b877f07ee0fb40a68ca30dc60ffc1ad81d28daf3174600406980d228c2363caf1180e16c495146c3817e3c52120c29b0466521c98e408d8d0209042fa8ce680d302340a280688d43127436b408d811a26da2aad3f31f2d0236046898684170d14554408d80d2448c046820b0d8d0d4696b87ed11ca31749218b58841728cc62e89f2811b01a404682330536082c163c17f0ac9082e034808d0d421b1c2aa831d04660a6c1a88745058e082c10b84690d850b1e37a9343205e0b1a105c50b139a289c0e1863f2442082a2aac069011a1b1c18e823305360d4436d8a3286a30bfc1a885548db70a6c119831d26864a1445689cd042e142c4e68a1d144e070c31f86011ffa082c86f8a108d8f1a8451b408d80d202344f084d502fe0bfc27d921f068a03644cf408d80d2023429ec79509a9023604686a1146e1e7c363408d80d21a8451b86c713c2135418e82ff068a02345a682170c7e3da2046c2f50a1604a43a28601015e0234175822d0a7a2732363c31b0d86085c0e1863f24860826471880b0411186e05a80b91286186c00c46c3969e4d0c5ac46a18d424c84034c06914051a86034905b140518f62b084fd0d5e03bc1b68ae6834702f40d14639946e289c6728a3280d3475c0348257143907ae19380bd1eb2041c080894303d5186e1b684008b5b0c3c5ae42c58a360b12163cc0725c22d62162c12b07ba02f47ac84e911de40aa0f5c2c52111068e28a91a08213146405f91a081d32034070409392864512034ca31136e04241f382f104461b6c03493e9012628dc4f983350d8e20ac5138807139a232c66f409385e228dc4c3938713e501a630d832702561b6c08483e70e8a1a8405d87d903d6088c30082f1121628dc4f08a27061e50ec2839367105620b441886390c7a236c40088170ffa1dac0bf86c3133e0b1c0f1815701d603a404981a3034a01a42d68c908d430bc42fcc9cd146e14ac28385f88c371b6c0848b370c3608cc14f8a37130e1a848fb83252711186e59b82230c020bc44c391f7121628dc4f0882d0a161a8430d8801102e20e40bf923901ea267c16381e301d6002236dc1090efa481c8eb8dbb19461ad43be8873044605564f08a2718ee27ca084ca31136e05541788601044604249f4833510621f045198ffd27d20cd441588db13e628dc50892230d8e27343708a26821328cc1f38b7702aa261c1788109105e1f8c19780bd1eb2334c5139049198a1274051909082ab26dc5188a33044605545bb8a37130e33942fccaff144d055651889b716ee28cc111860105e20ca43a2833b105a20bc40087e30f7e17e41818233130e02f47ac8db915fe03cc0e08a2703c212740aa86fd25ca04922fcc3290bf22bfc4c345f98c02088c19d88310f823ff441787e3144e28444c3849d017a3d642c680f3024a039c2fc46d78d76473497a46d585be0842368ca370d1a261a367cc51066d1b3605c80188d8f0c3ca2546a1939a28c430dd2c50a56142c4c344cd8efa1332270c03f001d134e28c8329060a1dec27084fb0ec64bcc26944cd8c36133492a463b860a16f406580b709c64154590818d0c1517063e885c08bef089410e8ac48393072490a45ed87c622621edc26f0eae361a0e2c3db0c7617dc0e285ec8d23142407f86c104fa0ae441c427b8c7e09ea32ec41b0b5e1972347c63f12cd09ee471880b11c2207413d46839a52104a331c4f308ad19360bd81fa8c8b12a43f741b98f3206e21a4c77f069117e627d841122a64c5c0ae94bd0e2517ce11982708b571d1445190a48a3b4c949d044ed860a189c2bd876289333f6480083ad1c0d0cc67ba8e3f07d63e12142c78724bd045636b88ea818714741988303050a315424c84ed0be6154c198851d050a030c0038a2113fe16ac08a89b304461a3450f41158d1a045450f821d139116ae36080fd092e140481685ab105612fc81e45f39d36154e19886450a390cc627694730662030c24c8a23018e22143e180c31b5627fa198c3310a3a0a1420cc32309950cc606180070662286c24c9473018e22143e188791036288420c89fe8933030c24c89ee86630514a398007018612642fc8b9d17d2128c93e83308a3b126414280c3000e154c2f9851d0efa051465186b5143627744f789ff01fa4c2c93f90508a3b154c14285f30a3a126406180070c9a286c4ee89ef045e27fc184930b1056198c51045f38be6154a301c603097e49f2331c81b236d154ea3986630932030c27680c7110a1f0c0a289ff0aa636ac4f746638932030c0039473143617e624b898324fa27ba1f6c54d07d9134e35584d28933126414285f925c6147406180070c9a286c51089ff0a02125c3468a1f0cc616ac19d84bf1056219405e8c2701e64a5c2364663844a08744cd817f1391193647882848bf3126428f85f9029a191699082848bf312642f9c2850186001c50d898313ba3f3449289fe8b9b4cac1424499850a1d1c061800728e6126450d80c710f221ec4429031206a1f0c51189ff29aa260c09585cd0be6287c3e68c4f136641144e445f381860a140038499143627fca3980c710f240c4a6a8983144614049e58a2122060c2c24489c88b9b51cc0638879206253544c188850f8627742fc8e6514420c2c9e589c9143e35040bf899a8b57128c7144499828a51cc00380c3050a286c063887b206a) (ReplayFast.packedGroup 6 0x952190c3190ab247bc51c4303958200a4041c08318b50b16190894e834f01b40d341eb842a127a0d1c1a3065e1d1c27c81eb05890b0e2ac89f519d228a2158c4b90bf509f612b80c284f702f478a425f89de279a12ac6bb195d092e18a8bb282a3140418482f309de054211ac0a10c4632d462141e183aa3e54914936083af38d494241d38d0e1c1c46088c310ca40d440441cf845e1d0496b81d30fcd072e38791130b0219a20e2d229207219a20c8d0271dfd063e17b873f284103fe1178db101fe4de2081c1530205062602e841082330034005811882a7054c717849882a70e941d883b31bf1045e7039299073e37f2081c2551c0902c601f8370815301dc0398018802b00546298015022e4b7c08b8145015221cc0a980150152045c0c481cf2586040c05881910e5e063c812806103733a8c6838e8f023e36fa0c8c6a30df208fc3a6819081630054054811703124e3c27d8153039e4b0c08186a30df208fc3a680ed01de02c40c8872f0e5a06e20c8cf6b0a7e3a740c88f450b42063c812806111663d7c2c78f6d1eca376476790e108ce0e8c1bd41b99d3a40940dc94b3227d06e6815906a831302a40c48872835f02747ad4189802a02a4a4b81890f5246b408b41898f52045c00a80a9060a1d141614153802a02a4182874502c6054c35182ab1b3a4624a5b87f90311054e0548873002a02a4a4b80150152045c0a991ad0f51054e095832704bd045e05480150e8a053408b81c701820c7c3bb4117815221cc00a814d022e02a40a987950f321e0c0dc871d035d06e65318aab154e06e453a41af838a06bc6028b5d15e2086c1a286c6838b2cec5d48bab175e2b3c31f821b0cbd06e6525827b154906be1a886d682a70a9c0d7823502a506be1538d3702c634fc308869b0d5a072c07080cf262506264398153a71e1abc69b8d3f02f608dc0c4860a822f00540548233029a0a6c18e83050d5e0cfc9c74103820617dc5ab821915d9040e5a18bcb04362b52054c0150152040c0dc81450a7a02a400a8103060a045c0a98b6b170a29ac62e8b890f06225c5c086c104fa08b447884dd1875054e08b815303c227ca0a9c1530205045e00a80a902060c7c0e3863a8207005405481030f2a1a7c29e86210d25040e00a80a9280e040c0548117035e2dac5c18b89028a0d4453541af820602a40e28145035d071608b8a36835f075c4f94117a0b602a2081c0150152501c05481450206045a0afc00b01e1045e00a83051466287451889cd130e28dc9a1850b0c7e289c6a388e111c623943df87c10fda3234052928b142212942d7865d0e1617d41584103802a02a43c1811709a902a605481af16de00540e3815f1722054c5e6814d24da02ec1958103178506be4f080a902be27cc0a6932318e5057e00a891f0b79054e90480148153280c4f08015015236dc054815f002a118c51b87410df20bbc84b8a31139a3994295863f105620b4263850711b6205c0a9876913e6287451386c50d920714409822f05de1d3412582470aea208c45b8688815306bc00a84fb223a1aac18186210152261c05e856f1a9619aa0d7c15f0152261c0d7815f1462273410e87a9287d06be84b89cd05de28c410e88cf105600540d78da51e4106be40d8a3313e606bc513415f869202a400a8621060a261c19380bd0dfa041c080817b03f607f4068803302bd0d2650183ed069228c44e68765043a0cec41588db25c20fdc5358aff17010fde17785f9130d0fb61a48a03146220d44e64349802a134c51b430389f61a6488e42b18d024e3213dd223043609ea0f3c0a10c564512034d16b029900564db806903ce1e4400a83031a11079e00a80692682280c00a8873029a0d2451982f105620c3c19b882b103627cc35e81e7218e27320f3c203017a079a1a4c14d056201a43bf86db139a02ec3ec8a33061e0bc419b882b11b647bc51342b180d21dfc51b41a98c3e1dfc1fb87610eb60b343ba859d0ccd055605992788287144c6d08942802b055489181a900d205540a28143002a27840f0c1d7146d00563cc84fb2496183417f875f02ba005415885c70cdd075e97689868353050c4f94155936e2784501814d028601a40d4879110ee134468482d113e6289c51b86cb02aa085483c89cc835327cc0d480bb06561a341178309026228cc36881d71cc61af44158a2710363e4c99b41a9845e0bd41848a33139a1f94415881b236e289c0d488a1146d06a63bf83f7194606a430c87d083af500c51b41d385ea205c0eb87b283531dfc3bc414380d2074c0a1879905fe0c741a3840309f6492c30688e6828701a40e989b713c20bd41a481570f3213ec92585f5139a070c10981e11006050c33787fb142216a40d443498f320bfc9ef899e83a7280c03485ad069218e459781d309660c3c58082ef056a0fb436792c714ad18e603485ad0c7212ce3c8814d01761f64259463983a601a42d68349029a02ec3ec899f043e18e22d6ca03136e1b840e9871300d233744f0873528761f942d64735905a20043898069133e055c85e85f52736070c4e64713843e085456246e18dc228dc8b3806883a705fc0e943ed96022cac7318b2483a701a41f681d30dc2280a37ec0bd1eb11b86519830f258a053419b882b11b647bc3708aff16491b860a689cd0eca1b6e10a8aff0c710fb63c8891683a7)) (q (ReplayFast.packedGroup 6 0x9f40728557000e067c0d68a55149e0c5452d41ad8f9a235c42b80c71309067e1258aa0800f001c04d40e58186026c07283ec81d340cc49f409b8136030a059c4311ba9026e04d827d047e022428f84f9029a0cf407485e70166124ca379455035a10b41338abf033d02ce11f80890136147c13e814d067a03a42f380b30406073408984bb1de63e2480d82631c2603340678643012a3964803865b1295098e7c481a1148e0ed480341cd847e02240748029057503a613e823f0112026c28f814d01660c7c17d834704c6044ca4e8873082a250c065836509f20e0416140b3864a0bec14d83468137147c29d827d047e02240a680e9013602cc1a2817f039902de05b84e2839b08cc18f82fb011e528c30686e30dd2062c4a1807900321f7420240b38a3e08fc044827d029a03a41198345058e1e8204dc345063e0bec96482ea811f073405983e10136023a1b6c0b70da903a613e823f0112147c0a682fb063e0d14302810901d106060aa8181128600641b680ef00ea5182074c53b0f421bcc312861128e203a42b2446d8a0a49f44fc89f508da27b2175c53b0f424e3c35785f5015e18442b2939504da0bac07681cd03020062308d38f0bea02bc16f86d5016602dc065863c81d3060c074460d84660bec3244605847e1b0c0444263a6e2098c9c0417381de05cca224603873a3fca0cfc19f1eaa375a0cfcf8f033e37822e2c5c505ba19b22fbc0331d191736a3880e08b8717242ea80e08aeb4e543ee8d4c8a771d1c3a287a0883312ac9c081ad082f03b400c433d85f62aba161c63709b23c9c20080cf113e0f4c2bc862e8413071c1808962835b10b483940d789f20f7430d408981ae125c1f681e704fa02240d682c3041238e2161c49701f60c5c11e84bf19861ad427780c30112039462689f9062a290a0d6c3ed04fa079c06b8089035a4f3406180e5092e117c71c89370aae1ad4678898e835b0fb413e81e701ae06b44be8315131d092e53d8315156d06b620c8088830b1d1c28c91ba8113125c17d8089062e03ec11e84bf09de330c35a8185053608248ff86af2356290c9a18a3e830b125c044831701f608f425f8cc30d6a13bc061818522d606b4161824b18210b0e201853a835b1e340914185847a13bc0c288730f060c5c65987ed11ca117c16189fb080629020c2c9f9080628fa044c185018602248b58c190aae105c4c74185818602248b5932b0aae031c43c88db067a263a044c0c30a3e170c2ba808912520612044c5750b86030c28f8089030b1e844b94089853608cc27c82fb271e1abc31293990c2609ac18e82fb030a06b40c380e112764254718808901a115d62e180c3092e117c28f81130de617dc2fc85cd0f4215d42778d7914fa03f43608efc8b9b117c08980c3125217322fcca79062a2ad22fbca77062a2ac22e6c5cd062a25f22e6ca7d14b6085c2e645c38b8613bc06385f710f64c8481a85132356030c37486e30c2e427a2fbc98b09de031c43e87bf0fc621ec81a887910ca206c24b85010bee25f418880fd0d8246dc8cc812708e21c2415c801f10921d522fbc45f022625f42e6c0fd2105170e990898c8aeb117c0898a7b01fa420c10b821b14b2293405082a702c641347288ed908962552158c82b1a81082607383170a0203ec35340d78b5a09f41f6820901ae4cac233898505621e7489e857501850ac606180a10c4628b45178a2b23fa2b8c6d7887881af079c1f685ad041209f42338985265614fc17d89b5120e28b451780d714560aa43ce88f9022627c407c8ede81af128c06b420983ce09f41f685ad041228a415889850186028429f85cd145e35e425085c28b9b14fc18b841914560f7428c84a3254a029420942b198a6030a104c27d03ce0fb42d68985018614141048a29136a28b415889610122170e20a8a0e84130c5c51489b50386085c4928a2f0c7e08242ac45bd948626fc4b08a1881af0be406b45138a262622269c66d0cde170c16e400789a6001a2d6c2e9000d163e3a384688563070c10b888d0f9908c625082b1141d035e0e1873f062e14140948525236a49cc65786dd008a21e435c86b70c821814410882301ae08c22bac2d9059a47722abc4ef131914fe2778a2c8a7b28bc3e489b48a2725dc3e6898c89a723a449544d18bfe0be434742e986060ba423441618fe20582263c513249912ce89189d2893f194c32c896688db13bc3e6841f23bd119e8b585cc83cf270413e81e707da154c072841912f211b424b89cb0aa61284233446d93a613bc282852508da21e4154831d04664a144ea449586463582233c8e9138d079e13e83ed03ce27442a9916b265625e423389d313aa0c74119829b19062b8a236c97913a64aa44e141e784fa079c1f643f3a4424a920f3c9d10a3e25e41f981e70f4225cc23341e78aa613f40f3874509464e3c2fa861308ce0c74119829b0aca02bc6ad80891c622acc4e789d5138e4a1420f890488cf270c62e89d487e7154c4bc84a30e8e119c277927d13860fcc23489ca87e72b8c43e87e310f640d427791d3056e1d4c34083f31ef1119e99089d288c7107c2d79000880703ec251860287ef49c458b43ed84fa3a6a1bdc9a90446273a072c4fd01c90dae2ab93aa86a30f747ae434986d6116a0d1c1a301850cfe07e86c108d90cbe07787da82d705aca3a4255892a) (q (ReplayFast.packedGroup 6 0x1fa48188cc301d650b43f188690f7e21e435f8243024e11ac91e92b30a51119e233898c881f13bc281840e883b182c6b341a383463a6c20e81090185154e2808a2c8aa30a847b044fb838e0bf482e8af51c75107649285530112107413e81e704be25ec11e858f13bd107620e84fb028a312c3c489850a0a146488f85d11a5a27c227dc14509f610742a9858f0a0328ac4a0898489f71074516858f0aa510760a2850109de031c995850109de154427d8789092e21ec81a87cd0abe25e44d4927d083a270a2afc87b206a21e440d8789265608f4289841d12fa03f48464551939e08f44c444fb89f614062a989d3028a125c280898d062e08f407d8cb3097e1fa428c818510d2035c23583730c6d152e1ee87ad114a3a5a28ec3510122487227dc4ef0b6e135a23ec4ad055a176439d847d0cd10b2e09482ca89f3033404a44cba2c21a54269414389fa1d149ed83dd0392050a07fc31701fd0b1e05f92bc856f0b1c4df41a9814218ac182905482a313e40a8827d092e14040d484ef0a4a21ec81a84cb000e13ec8e982b70eaa17d4336878d13b113ee9958a6689f3054413e84970a0213e40d4c4cb0352054400389e689970544265800713d2054413e84ef000e1d644bd44f989de149443c9031000e53544bd44cb82a209f400380c3099645fc4f344cb800e081e4bd89e9268627920a8c4cb040e0bdc27784970a02149443d90350eaa17d40a8878d0cd9135e4c5823d13a1054674d814509964b4c10384ef092e140429288850f8616dc2658a0702a239944fb830b09122742265c20705ee13bc24b85010a4a21ec81a87550bea21e481885b704fa12cc2af898b0dea2902259c4b3098f125c2808525110a1f0c3ac940312fd099e0548964840f081c0d48267131a3f349958a0884cf068c10341a98352030a103c2670186081c26384670f3a290c18a89f9028a23e44c682cf01f6449c35a93bf09a5081e13380c31f9a081c12b898c898f45fc50444b394163f344c7426784ce119c51f8a4326861872133c267141228fc7318a4284cf030c13e8c5304ce0bd42598a0b238a263a259c4b326863f3450344b392fe398c4c5426784ce26ba24fc17f083112363978f12840f45fc06141398272081c920446d89f6115c78e8452885728946298a428833188c621837b0142457a0c9c0990d99060617984ef0a0a23440c0891103250cfe24e833e812713e4049424185f60902201c2df0a39054e249815287ef15442e0437b846a43ca0c2c4f9030905ce3588172839302e42634089847e022204cc09903910db618588f485b70b6c3b941df83be001219ec33d1c7a07745d6433d9ea235147c3424985ea055c91d824901ce08b492742eb8b021aca0c0c4ef03010b2e11782cb1b610b1e4f48157134d0b0e26b841284cf26ec73189be84c74a6c2a5424f96062c3c64f8b08849712cc4e2423b841227e20f5c1eb06f508265168ce91485046608c949120ee028a0c2c12d086206120e6c5f5015e0fd20cfc78524a9060624f88d081cb10e41fa40c189de28fa04dc747065a478c18080a101362bd461d409b8142023c104836d0031001e28f823f011209f400380c3029a0c040e3831f0182028457a824e800f030c1f6809b09de001c11f8089165203940cf8493094612840c08c19091a285452082f90bf640d447d419f81ca141404d84ef000e08fc04482fb0a4a21e443d9035039a08cc60c829b2716023c4df819f0e41073611f8089000e026c072850509de149443e87bf24fa2ca40e6878d18821ad433785a9266a27da0e6c09b01ca0734277823a839b1414277852510f240c493e8759191a029478a89f081cb001c11f8089165209f4215809b09de001c11f808905f609f407282330536023c1748ccf0a4a21ec81a89770de2067e3408f79272a062c20b40e5800e08fc044831f22f2001c04d84ef047e0224594827d05d226142fc897d1622263a04dc09b000e45ac11f8089165203943038c19147e27e42018a2c81cb026c003916b047e02245948181011e03940cf8a3f14864d0c0d6c2e90a7d039624b84a301ca2ffa0cfc29b0a0a149443c938b1485060613e82e90226527411f8089063e060492340e5892603940598365083202a46b140e5894612845f2409b800e45ac13e898c800f030c13e851f029a001c11f808904fa026c0cf80e5035a262451d8a3d09de1d6451441ad800e08fc044809b033e28f413e809b01ca001c4c4831b147613bc0d684a111d2284a0d6d27d236a23b44fa4007847e022404d8007033f0c7c265400781ca001c0cf81ad137e26f42778759136906b60cf80e5035a290c27787cd11ae215c0638a2e835b067c003809b0552039413e823f011206b40bf88fb0c1a40d435a87cd224e03ec51641ad863608fc044831f035a13bc3e682f923a623349b589f0835b06b429f831513f106b618d91d31459067e00381ad047e022404d82a905f6067c04d80e50d524dc44de84ef135a25644d841ad8136001c07281ad0a0a1aa49b885bc835b026c11f808905520bec0d6819f8466067a0d6c09b01ca1aa49b884ad035a1f343f788cc835b06b4a5489f90942107c1fb41ad88da128450b400781ca09f400389770aae06b44c64007800e08cc04d82a905f608fc044819f82fe067c354916e833f1b7c11982a905f6521c256909c800f) (ReplayFast.packedGroup 6 0x2a2217ac007130d0b760038aa4859b001c5dc42c3800e2c02160c00716f50aee0038b84856f001c5c3427d800e2caa139c007136d099e0038a0284bf001c51b4259800e284212ac0071439092e00389e0848f001c5194243800e267a11ec007084d082e0038420840f001c4e641e7800e28c20f1c007180107860038bdc839f001c5ed41ad800e2dc20d4c82919d9068e3cb88a88313142c18680f9270e432c15c93788303263ca6a8a2e82a700441f2836e82a31b9c857414389ee1e4c29c41318e921d2c0704125865a3cba081c2cd1e5903ae02c838c818f23140ed81dd1c4d030e66c8e688183102442240918f722182047d22f105502260818153011212641d48fde81130ed4a4d40699d3a06240cb40458a1e13a2003c007008a01a4044808f0185022602289e301222764044814512f50226022808904be068c4f480c30eb20ba44ef4091808a02244f381a313d2030c0c0825712f5022602280c300d202244f1808f82a21b0c4ef4089808a02244ec8145008a02244ec808f0b5a277a047c045034627a418a820727ee275a044c04500d2030c0d489ab034627a418791f7105602fc929903112f632cc78a89de808b030c0638045092601a40d180eb09de030424b84a10122022450c8a0f085a023c4fe896f0f3a05144d884cb08fa2604073837b133204a418d81571e263c940e782a313d9023e1878125059217642fa841906f6266433689b10e5a42c2044c045018e030c0488069092e030407582f709de023c24983650bae17ec13383cf11b210c43e193bd0d4a1a542e2866b0f3a183c16e838b070602249f68a00824b0c3c68740918942125c06080eb0186124c04882e9141d024617b84ef01861a2c2fd88d5100a0ba40618a29133a0d4420a85f5012202840f189b48183030406140eb8186125c21540c787da448c06180450183125c25182e9145502260d189fb141608bc98582ef092e12844168a2f01122862022c0450182031c07583150b5a030c0349253130903ae061806924a625f2063c0c1018601a40d181428183011406180c1018e03ac27789f9062a10aa075d27d0eb2079c4f840c78182011474f91230a0a068c07585ad018d03ae936934313ed031e4f88c211259030602281a313f608bc58b831301f24de2022c0c703c203ac0608145024a0a8c28180c300d226342ab82f7008a14942fa887b206a1d4c34081310a2605443ce941f130904c6050905c824b05144c5840f1319030603480eb03c2031c28180c301820494151938b10f206b42924125818e078407580c10262030c1748552818301a4281815101820a8c9c588790a4a14a42778a3b01f6107c9448a170ca612e47b140c18eb24d0c06040eb83c2031c03480eb1d3e4b1c2ab812481d7082c0f080c70a7e03ac500420b8186078406380690416494c0d185570965082e7e68dbd0eb107860f080c307da0bfc312916b00d2448c0d4817f21e6082c1748a28841701a40bf820b018508c60ae8cd084170ba40c689b5145608c44ce41e187da051406180c700d206a41f6912322d607844c589890416107c4c0916b1312448c4c581a912ee0bfc312818d06a210541fc817f12ea08c62f085e884171aec294887910fa236c3df8767266a16c4328855112e90786034891b01f64d0c0bf9289137628e487989a30ca6192c10581e083cf0c6c1f980c2824b03ac4bf40c78186068c0928a4304860bdc27781a3018605440638a3d10f640d43aa87cd0bea427c4df41258346030c03487450462068c0f38a0b22462904061916b05fe189403481a9137e0bd422f8145131e03ec05f823d01ce049482b87e1058205fc40b82b7048d08f60d18a3d1482030c03483250a3e0f740c682c3047a286425d85df08c508f627e83651eba116c44f815c83cf068c03480c30e8a079c118c2bb145d079e0d1806901863f340a1d253131d03ae17787ea811b0d147894089902e4e04a139370810728548918a1680d309f4034897900d2022404180c305d202340a88984811b13bc4c48985092e35e2044c069011225ec28f91d7018601a4174898d18a6020c18c874101d6130c4c2897f12ee119c17f9123038626244c58321042e1a8404688de81d7020c03480eb224601a44c280830632095426b40eb898e2a0a041c0690346263a034c0690106050c27780ea828701a404181e701860ba44e58fcd2686092c4e840eb81860ba418d91d31395020e03481a313a901a607580690112020c277875901860ba44ef82f7018613bc3ac8501028628043e2823106d9050e27787590f3a0d2c50784a11625020e03480eb011213bc3ac80c30286278c4ef82730106107c4ed414389de1d6406182f705d228a431f84d112ce2f4c4da40eb80d213bc11e80c30346090a034c0c301d6054421580c30a3e01a2075c0eb0186050c12c842b85d228b212cc50501121d1406184690186314c1ee81a31452277c29e89b50ab218fc500821705ea237c471912310021f045158661141e1474867414381122b2c07d87ed2512239431f832113c628ec8918fcd140903ae06181a3148603ac0a88143145d03ae0d18a43011227a428280c3147a03ac52093fd224626fc50582171f9a09649108a2e81d7068c51e808913d2030c1f3842b137e03ac121c2e9145d03ae25183170a0a04a411e8acb01f6415c26084bf0fce))))) (q (q (q (ReplayFast.packedGroup 6 0x90c1a2855d09f219ec21482bb0b623d943298fbc83c7001c38793050afe15e49e281e31ece3f0478f84290ca63ec20f1c1e3049209f614b82c284931a1c55c81a883c709f42ff81e28127052c00380930715062e7c5864b1f19048e27b800681b31e8421340938296024c06c81231882097c1518247028a0bd49a185cb0631048e04982a3048e055412582a104860c94259814503520bd40e382fd03163304091825f057e3a6461e4123838e0bf40c58cc101261d1c64040d9868a024e0aa814b0496024c0a58007028a06340bf832502aa0e2c12182f503ce036412f874702464b243bd8c4d06860c6426e84b3048e03ec0d485b10d0e071c6708b211db608ac76e40d9864a052c0a282f50486001c1c58155271623349fd825501b2028427d40d9835243cc06c40938296001c0a2818b02fe0b843ce878d080a0e2c12182f504be091c17b938b0d0e4d0c40a88cd0ea6436c18c8c3d0bea127c04981a9020a0922202c14b07bb055412542e1864a0b841a340c7818e38da14bc2b70bfe278a022c4f507ba0112134cf671f7606740d08f1f006637b20aac155052e10120aac725031a0a6c0c582fb04d2062c0a2832502aa40ec290c0ef0c51101614d818b05f60c940aa818d04d25274892426984660c9413487db04da4d4c49d869d0809145e429849992ae00fc81b447d89e6452a195c32b1775106624c90c11bf60e4470143619e363b0408f8dd2869b3e9c76a811f1bc90cae9128bbc84f73e6c7d283971bcd073e0e781e10d7a0c82130c0070716098412bc25704a9098613d824b07ce051413380bd05be1f64669841909e20bcc28b825f069608bc1308e65059201fc3408687105617d40d4824725be0264256886d040e1edc63e8361275d0b7e08481e684f7334c13d80bd25be42a213dc27b0212079c23e80bd0fb20b7c923820685bf11f405e82df01a201d4103832b18360d3216fc47d017a001c103832b24b649e416f82d1281a0aaca42852088fb0514101800704f611f412a407f85e201fc19b44798d0213c4130434f869e3e6c7ce83b11f3d0d3e1a78fad074e3eda1a7c3ab074a3eba084c257000e191c23c8109040e0c2c1a7429d853a318a084d2df035211e408480bb0a46097c18791bf266230f223cc14504cd04262918145000e191c23c81092412099c323841f187a50e446c87c31b560d2a291c00707150f6e1ed88728a3f260ca6a8a1a87b70f6c15986af09dd147677a8e1502363aea289ced71b12379a11bc301046e1a5c13545058a060e6c7064503822e14041d883991c0114061da83b30c0513f67da8fbf076a37c2199c2f30665045e08b9299076e0e847f644ef860217ca26bc27104660aca26ac39d23d5134649c913688d311a46cb8c7f1261132e2858af6899303ec500432f860205bc19744c798f2222c1ea44c38b0e349a199d219066511a66cb846907520e4470044699bf20e747e943f388b24adc85183d683ff0c1430a81fe846308c407042dd940a28e451486f908d2130c00382dd1f960fca261c469098627d451c86911311130e2348a3913120c34a6a90310fda20ac47291ef147a1a145ba8a3a88d3051c0f343f18d760ac61878b1a853f20ac21684a91a0109ce7ca94511f1d07ae0a38258835306144bb814704e5069e25786f6830b09cc0c2814b135d06160c284c3035106164dd8185137e4d0c62e89b5135a07ac4dc8835135205fc4c885b11a82089441588310ffa148c0d389b083d726ec0c289bf268626d413984a907e106164dd8273053e26d40f589b90f16061214fc30d04e653548e287e90572435c40e91b70d0a26b20f5c2730e8e0ac43c089bd16ea20b481a932708d226ca0d4c27303d626d40d489bf0f0e0ac20d4c29f035226aa0f5c1eb1f9a26fc14f89aa856322a413941a98a160bbc18682731f9a399441c89b5105603cc46d81a8853f130c4dc850b04e61c6486b852b007226a44d6832502fe0a7c1198991250a0ac20c2c18507e1130e1f882730f3606121f8c4c1135e09cc27983f11376338c4da80fb29aa1fa440e84c30e32335438d89ab0d6a41444d644c3a1ae47121f8c4c1135e0c3413983f121ae471419b89b5105614342168d01176a26fa1f8c4c1135e09cc3cb88731356332c45489bf1cc626d20c2c273098226bc1868493115212dc25a89b5137626c428480fb29aa1f9c3f487ed10aa1f8c43488e5024e47bc4df8969030a3d0c4d689b30d6a19b443584710bea132425f8397073a0fc2260c14b04e507ae13985110f0e489c4d683130a125354818882b16ea26f438c89ab125a50ec35a812503d512e63cb86d28967091c0f3881904950aee13e81570575129e27a8e6e8947372476c81211d2112863278f3b06d9126603390c1073a0ea47ea4443936617fc51142e39372110c50f426985c6000c1344185830a035c94f4497800e1eaa23ec38b04e6081c15e826688d715f42c18670869f0e2c12a820703ce30f41a7446788160342231ce571cd6194c32d901e88574c5c2f04015859e4bfa003c007002904fe003813e8853001c56f4427800e1352211c00728991086003942e883f001c5f64419800e4fa220ac00718d9103e003842287e7001c60143ed800e2fba1c5c00714690e0e003895c86db001c2144351800e129a1a5c00713e50c860038b948633001c5134315800e) (ReplayFast.packedGroup 6 0x2ec92992df021a028c559418587a611a4041414988e21314237412b8a0e1aec24e91ca824b32ac22d410b876a0e747d4409b8f26229a047c4cf1951020e0f589810136285c12c810b142a023c50c8511217e27f40418125142647c40c2819f042a271a092c09b142e096485f89fd02162854111821d136213344e3408f83d6260404d8a1704b2042c50a871913b60c6c04181bb13fa04944f68149142620d41118e65138e023c4d841258136285c12c810b142a1c644ed81bb13fa0bbc0f593871301020e04d810b024a020c4fe412583d6260404d8a1704b2042c50a871913b60bbc8ea8921141d042e12c81ad0216283c09293431431042e12c814b024a28640858981025609644fe833b0c8a20aa095c259032e049450c8c5d13da0524509821d044a04aa0a4c09b142e09648f881a9043e0854095c99902fe271a085c2590136285c095810b09ee1d14254842d0d5e4e3c560914c8217049450c8259029227f418789db1cca20ac46d81a3142607844f692c70216271c31f88290ed1068e12c809b0346285a0f0c125143209640a489fd061e3994415881b05de1af49f790512646271a092c259035a026c50b8259217e27f43c0830d03c2276c7328fcd1056283c40d8f0513da08bc07c8c650d6a4be409289c683c3026c50b843d04b1074e28480fb093a074a0ddc14b04b1026e12c809b032f052c4fe409b8136065a0cac50707e1026e12c81471302143404d8a190e9a410c14f929c8137096404d89ed032e3c140a3878b1302284c5ba882d206a4c9c0ca419784b2283c7e581ac8137065c12c809b14261e2c0f589811f9622a4507419784b228640cb81ad828e26020cbc74d20864e1a04dc74d208607ac4c0809b270e286204dc1eb1302026c41590311b62283c0cb819585d2283204dc197141a07ac4c0930b189e06544ed809b138d065e18484f119fe46fc10e89b12412271a0cac93f1361011e10681bb1e324ffc02341758cb6408a03fc30f00fd011e142828900c2065c10681bb1e3205d408b8089257e11fc0ca8261225641ec64e8047035a0dc42c394bf017e346a0d6c3fb0849011e0238d811b2a0ecc61b4195841a3c640ba8117037611fc044828900c2051c895907b193a0624014804483132cb41b84175850a0a240308195040206ec07981ad028e03cc14481bb04020184142819504ba065c0d6847f090a06ac895907d20f632740ba8b9b03120aac1568b7918e62ef20c4c1e109e63f14a38903708aa161c0704175835a05d44f6818903c30abc1a288a883130a9c0c48a7f151a1af4a0e82ed05e60bc41388a8f14a21a6c20e4189a7221fa440e827f03120caa0bac8af12420aac156817514e22e345cc81cf8a16366a0bac17504f2207c3f69391130105d615c822f14d205d45b641ad84c20c540f08321052e10849c881cf0fd20aac40e923f035909761448061040206ec07981eb04ba1ad44c08a19052227b214bc31503c20c84148c50b214e432a142c1bb0b4e16940b4425d81e6043c071848709fe143418a81e10642108486587e9103a09fc13c81cf045e06b415481890599083638881bb22ae05a2100c1bb0512018428a820d02a235cc100420d8a2a01848d68fdb01c6043a100c1bb19a60804144806103760cb41428747225641ec0878017025a038c148820d0ac2097481b814c85231d1c19691e3025a005c0a6874701a2011405142858a2a0a2419182a720e2054470b42018376080428a8289064641c41a29254840306ec14482af052e080445a82de84031454030810f01c63f6c142814c83770a240dd8ebd1d3a0a44794820122423ca438b8061051242640899079068a5114a2742918512456c0dd87111e320a2474e806121320aec14881e70a4619ac3a680bf01a20d148a985470f4a1c8c658429185120a4215dcf19051219bc0f382918212044a0ddcf1903760f54148828903d6044a14bcf190f0a19ba0ddcf19051206c497892e90376044c68e812d01c64b7c0a383cf0212001c0f390790cd60b9c6d6814107e90a4678c8289071e045c0d88d1c84d33dbc7da865b1f7d093699581e68493092c1a582f51cba091a0f1d32b04bd072e3c48426838b1e5c6ac41a18d5e51120bac50b107105560de85e6822f045c28185010a0a37fa06cd205037d024e0a58092816f16c438240a785fa48ca049c0a70cea051405380b70a46024c35a80d907ba097c17a82470a160c6c3438ced2396237c252849d206a096418c88370dca171461e40d982aa092c0a282f5016e097c0aa80a702fe036411a837b0a460bdc04986b519da237c4708817206a1efc2608243048e055c343824d000a1d44383870501ce0ec42fa84931a16096206cc523187a036441b824681b3233405b8145068a097c9c582f4814f19f40bf824302aa05fc06c82a30126029c0ba8f6f1f7e06840ce8df11e2e3c920bac155012605fc06c82a3014e1b7c38a87330aba033404a867b085205d47b2864f0aa905d611081a881b302dc0aa800701b102de0bf85230126055436c80b703c632540ba80b703c6325404986d902fe148c00381550396071412181a90496091c0ab919083c70a2c0494175848612cc0d440b781261dbc3c686eb0db21d1c0bf852302aa0c7c1a1834503c605d40e3920b016e0a420bac345000e090c124922902ea09a4879841e8493)) (q (ReplayFast.packedGroup 6 0x5fc1dd80650232028ca4e8085021a47240a1c50f0299048e64e85a700a60ff4068410f8082162c001825302fa07bc21d40178006162c02088dd193a030c30481990356029c0bf820307760e3c64e85a700a60194335810b03ce13cc2878539017603440a5810d002e0484051810f20f63a840ea920b001e044c11387a308be203c40886f910e2217c3d8835106da4002090c10b0241043e00b866b0216034410180a303aa482c00785130f461be408787b109423da2087cedb1f6e047c6f5410d8032043c043884d0159042e2318e6b0246062a053c00300823274053810d0006010464e80c3077618240d5858b0b4e014c056800300823274053810b193a019400c8743011610b48bb40a7817e18240d580030b16010464e85a700a6030c1dd844f09e6113426780ad1d3a010464e85a70b1604f4894814304b6053433f8f7901c2029c0be4143841e0a4c74e41239cd6193c32a8f90824319ac69781e6821b1104205410b81c6102a060c533018103c62cf80c1071901d603a8071003103be00b80f081bb0034009807c81b305ec7c040ad8946329c08e811f1b810226a498089023a04846e6409b8b4e16840c240899d663a4c08f8dc4808702241eb8082807b3b4477486531de1003e007809d007a05940ff81fb00ea001c2878123060a02b402180d90ebe026c29b845307ae10bc2e140d98246001c3ab844b0a7102b6007809d007a05940fd80070a1e048c1b4809b0eae111c29c409b801e00f40b28305013a07dc04d80070296305403a81fb0c4e47c406c82af18a6048c3af853708da10bc0c3860a813703bc0d0403d801e001c287814b23e202b40b78033007a010404d82b50286020c2f381ad09f902b60078007013a052c8f881fb0c4e02b408680d1031a0ad4085803f01ba12d41eb92b70bc1037604185e701b9042e00381430106179c45d810a831b03bc1ed414386d212d41f9410d815a001c007809d029647c403b8031006a020c2f380dd07b60ad206ec34f0a6e3ed47d183a71f7d02b6003850f013502a620d8082801f001c28791f1001e02a408680d1015a01ec0c6814301ba15341bf842b079d0376003850f031a048c29c80a9021a0344056807b001e0374081d15308a5037657a83050e8a1d5c0fd8103080616241a0869b0ae102b6054810d01a2001c28791f102460c140d18f31015a14e43af80dd0377404420841a3800e143c0c681230a72020c054810d01a2003c04c81a308a61d5c0fd90b5069d068e2188d91205506360038123060a14dc83386150a9204342d38410821b001c287809b019a064c0548af5001e048c3a2810d030a10c4205410d8346003c0c6859f019a0f4404180070a1e048c29c840d09be064c0548c4708a61d5c0fd8ef70219068e0c6859f000e0334007853712a6067e20c8082831b02a47988007019a064c57a800f23e2048c18287451b3e177c21b840b124d037e54280fb178902a606580a8815b001c3c991f1024613b40d140a981be001c09183050152419c0078099019e14dc056819f0702311c00c40df800e048c18280a920ce349c007850f01321d1406580cf015a4c5c0cf83811982006406f88a309d102b6003879323e2048c04181bb09da06b2054c0cf0152001c3c9818d0c4e003c04c91f1038e067c1c0801901be02b20e3c0cb0377020c0d181ac81530634003850f02460c14054418d8c2a003c0038305031a033c06589530a92352c1d78082831b048c0078757031906b629b80888347352c2ef419f819e46720c6c45b031a064c8a9418d8862116a06ece41254d02b6003850f0bea02bc3a2812309d21d5c29b91d08153328429c406f92ae1d5c454400f800e052c62991f1060a063460a8147096a332c00782dd1312008637b8a3c801f067c0038c5302460c140c684b512a61d5c00780cb00de008406d806102f501be8a9845680430c140038c53031a067c313800f019601bc25a8c15029602648f88021085603141c080ad056a144c9a286530cb63ef2010c305000e314c0c6819f18b6003c0f681f3019601bc4a98757096a332c60a85f5015e1d1401080c5037e0dfc128828717f6182a010c3bd0821003e037819f060a001c629818d12a61d5c25a8c150bea02bc0a5809923e2048c3a2842501a2059c0c9843108ae102c00780c518b6325c068838f03aa131c16e8199018a06cc1a68361015237643f9802122c902a61b085130ca637bc87b8fc880df067c182800718a606344a98757096a30540a58099024601cc03d80a9019e10c422b80ed01b6037415a93bb03ee0b640e3806e833f0c140038c53031a048c69386af096a10fc0cf807b019e36140fd419f800e143c1828c53031a349c0cf843f096a1abc09180c5082202e427180cb0b5607ec2e48d84833f1a642c3837f01c216ac1c08c8a831b411c2618370827f002c0068bd88003082c09f885b00021f1a0a0c303058104966f28ed502363a9208bcbd7022e38ac0ed8e48822f07640ee8f3c821724f426a810b1f49043613d92671bc60e747cc40bb828e098405d8cde80db01b404140c587aa045c04140bb828e04240f380bb021a0a3c080848902820514003925325be41e4062841308220f948a9818d0a8e0b1c1f182d106d201dc1448575084a322409284550a8a0f043d2866e821b4124662810d058d065e1fa9046821b) (q (ReplayFast.packedGroup 6 0x330409d819104161c2a086c31d0f3a44f41258ae103520a8c0498207021a245c121410d82ae084c086421f848e02343c6825f26860c6428593910fce1fb4930903511ca33043b586b50132001c10f829d0a421c9210fc38b048e092c41b83031879078e123834b18ba078a0c2c18504aa051417a81e3268607c61748318830b024c10381c3000e0e2c17c814505ea0c5c18e873f2656097c43a88cd206a23ec0878c2904960a8467d8157048505d6084812d869603e417a411f833216c410d92a281e304b4a0a40c98cb205d204ac50f0142422c57a848e800308840ab8000811b0bf49ef402b9c8a393c1068e4c8047008c0f980651bb5008e6ee82191ee1007e0078e6c8003007c6e880231d7e000408f8f0680473bfc0008046803f000477f801f008e3afa00fc08d003e008c1df8f0307963c242ca802b000a000404a8f06811b023477f801f00460f2c78480011e0e1c0437f8f0f1e2211441468e95023a3afa046c01f00460efc78183cb1e12165401580011e0e023442588710472007c77f86f91e260d1403d82b2812b025469d4023803e0004783802301920f148698f0881933c0c064859b21a1032678180cf1e02001471283eb004e007c147808c812b212c4388238811b00ac10f801e80473ccc780802b000a007c0008f07004e0fac01182388107013c13180828057117c27c402390de094a00fc0011e0e007c78181db0009007e00280011e0e321c65f806503423c0460b8f088003096400f8f0101e2000478183c31ba2008c0158f090ad2023404a8890811b02340158f09003e3c042b4800501e22204786859104b902568328c68811b0004781819918f2418c04980bb0299000600f8f01000a00ac1b98185011a0254064802b1e120fac4408000811b12ac078401f9dfe123407883c91ba20eec78180050056112474a801f02363afc136808d03e109b66e88f090b2a066495941f185120aca078c02b1e1203c46e881a3000903c677f802b1e1200140ff81f11e0100ae0788dd1005612a427c402b84da03c46e883cd00563c0c1488f01035a0012148c0f11ba20f3425d8c87197e3492078c0f100090a3e423906504a5098e878825a81e303c412cc5371e2503c60788f130e563c4c00387ab068a3bfa078c02b1e06191c0f0804b04b221648708f0d0b32089a015c0050a823afc1e0828f00560f0480884b1052232fc0158c8700b20f0413180f10a623c4a131c02b2022098c0de8efe84c712c429b8f828057167c1e08c87197e00ac73082632022305c02c84730a8e0a4c604429182aa3bfa131c0050a823afc1e0828e805700142a08ebf07820a3c1e08d29197e321c5608c87197e305c78082911e220f04786859700be0014136859f036a44cc2f291b11e1e158c2bc8e950ce63c2c01585eb07d20e0c13140c981923892149c0a51e2a06d405280051ba20804780910d21fd0a4613683c108f612ea147cdd10402046c78084491d2909b63958f12846f29849048062829312740a441f78f3a0d5c1548b290f3a44f417e82d904da2b84497829105ae0b140fb80cd1fd201f402c841083ef477467a892f051e08dc0fb8db323061cf211bcc23046e3824021429195c21e747e1426d89261e7417e913d02960c1c16b82a9058a1aa4256826d01ce0bd45838318851f09b405686970226119498a83c6850f12bc0e2428585f206a213dc3ff0b9909e6054818d200109c601a8188822f077c19e81db022d09761c785ba84b70e3c2074259871e0db2129c38f06b909461c7835e84730e3c1a84227871e0de210fc38f21c5020e1c7837680d701ac0414219875a020a107c5b3010508361d580828417129404142018752020a0ffc3a7010507ce1d9808283df126c04141ed8746020a0f5c3a1010507a61cf808283c30e7404141dd8736020a0edc3990105075e1cb808283a30e5404141c78726020a0d6c391010506ae1db808283470ed404141a18762020a0c8c5b5010506362d7808283170c4c1654001873600020bec5190a9505be99581ca80a704c4029415f8ab60fda0a8c1470211050e28a815082431c640034115807e0dc422088b8821f04a40eb410d83320642061c1310ae102c641a80092471029e18c81471309021e2be80b08027004c0af4041822a0102032c3a5010501061308c4b0299005e103821904cd000e020858b000601942d38c9d0c12030c02981ab0776029c00b8e9d01a2043404381e9199207bc0bd8ce1047202b414c9483221e053428783e31099021e087810d0006010464e80a70b16169c02980d1002e3a7468280871ab607440514087802e34142c58041021e04340538003193a030c30481ab11ba32742d3805301a23a740328121085a1f640918019010e050c499814c82470414a4e4121993a169c02983bb07c60484426850f0a360532090c5a700ca0f8c2c6855b01a202b412d909d024219bc209866b0a1e0d6c3d241218232461c0884119828e0b7a087c00300823274053858b0b4e014c06888dd07fa0482086c0030082327406180a70b16169c02980d1002e3a741dd860901c206ac0868d0528e23cd412d8295021e02b2086c42f000607a466481ef18be338422880ac810b10cc372867924de0f8431440178b1601040018c9d0186029c00b81230c1206ac2d3805301a20fe40f9837d193a169c02980d10176) (ReplayFast.packedGroup 6 0x30e0618fb081fb08040f98fe0818737b41008fa0817b0b8c0d48601088502de1dd844903120e32050c2f10351026604c8fe5200e0804709409981323f740f98dfa8133019410c8e0a812713cc00b408d9cea39cc0328e768047008c7b98f7d0402377a00bc06104ce001c1c582f3002e0d2c96880931056042413080bd11b621940f3831919d203f412f92d31e42104412386b506e6052200bc061029a02340d48099000e0e2c030826701760c9c05e8119040e1bf418581070202136c0bd85f701a2310c0fd8075187a17d412180170e510236291808d012701840a6408d80c2099c05d8207057a095a030c0610696001c1c5808d03520a14049820701760bd405b824b0186091c62e825f265603e462e825f014223340f385ff015e03fa050c81b01423ca207fcc5d04be1d1c18988750ea21d5412a868109d612f425f90cb0fd221a419f831902861454216815f26e2323c10583df07b2038407383488187024c10380bb05ea01841a580b704960c7c003838b011a0a140d4913d0f12097c9b592f7119a0c6443a80bf1e2a095205bc093040e02ec17a80c32792097c28580b6818701841a5822f047e024c10380bb05ea001c1c5808d0352091c124831923ce097c30381e727a2233463d40b780c20d2c1178093040e02ec17a831301f24de4865409380c20d2c049824b045e02340d481c30622001c1c582850e7e02dc123814508460bd4a16919b11be23348fd8c7b049a097a05bc0930496001c1c5808d050a06a439f8061069602dc0a282f4816f08bc0e183110252062ca1683190fce010496b825e812701840a282f50126091c05b913d0f3a1e240f3825f02ea307205bc32304be0b5c04982470552051417a82fb011a06a40e1800707160a14030834b25ee09dc18c88cd021a4c4443a81e704aa1e742694093828a0bd404681a90386001c1c5828500c20d2c049832304be4bdc13b8319119a21d4174825481271be40a282f505f6080c04681a9000e0e2c0308093068e04b40f181e70a7617fc10b811f015e3d9c84182430a9e31bc3178113039217c48434093828a080c04681a900c20a9c121812d0426324c841408d828a01841a5808d048e0bd462e825f012648241034093811a0bd403082470696317412f8323025a024c3f4881d0a321dec050c6b504fd024e1a5820305ea0c4c09690b70265023617e8061028a0bd4096808d03ee245415481e7040e307424a825e811b01840a2812d05ea0d2c125822f011a081c188809316b6097a049c08d040e092c030834b0082051418c80ff05e90236046825f04ea072a046c061069602ec17a8313025a092c1178b5a80c3001c0308093040d01860a2838b011a079c17a831d00c2090c10d80a103520a1405b824b05f625cc119829b020a04343c4928504bd02de05081a900c2090c0a2838b011a08fc08782a3096502860a2838b011a079c030824305ea0c7405082550bfa02bc061824b05ee4fec26588d304be1efc9e68519048e1a1c95a80b681870bf40a2838b011a079c030824304360bd418e813881430bf40a2838b011a079c030824304360bd418e80a115ea030c125813984660a6c919810506aa48c412f83750c7e23cc94441058536090c0a2838b011a079c1238241263d030e0308243028a0bd418b838b011a079c06193cd048e1a1c082923d118240c465981f0820b091c0508af502fa082a061c145071602340f382f504be490c47287ed0dea07c2030c145071602340f382f50186092c17b806104be18fc94484cb01f607c412a40618716030c12582f7063a0a8409d81a905fa4f7c0a2808d03ce0bd42118789048e1a1c09c8061119a4fec86d8bd304a9018618b838b0e7e40c44108cb3045a0c6437582e901320a6408280610c5201d40bd81651aba06fa09cc0c3027606a417e93df0f12092c123838b0d0e0bdc0a282f5062e02340f381c102ae1d444669031196604e20abc5f50bfa07f40508254818704ec0d482fd27be0c740a282f50716023415082331a7e055c3c482470d020c5c0f380c302c61ad4375831901f62b2c24e87e70fd2330c81a87bf097e1c0c32b874e82c70a840b1829d05fa0c748de8937020a018419780d8818704ec0d482fd27be0c740a282f50716023415082331a7e030c0abc1e704be1e8431f92890e1a23ca061c2fd05420c743c48519048e08cc69f829d25921dec377831908961ba424e8cfd02d6030a09dc2a1028a0bd418b838b011a079c18e82f9021e092c17d8233021a40c49428cb304be04e69648318821f070c0f38217071617fc0ea82f5062e108c11f818f1ece237c2b6924304be05bc12382eb213504362ff87ff119a31ac9568750811b0434123808d030a06a2046c08d265604ea046c2f50126081c18b873f021a091c18e808d05421e3412f93430a160c6410f80f302ae092c17b82e9187a20dc466903111b604e4087415785fa02343c6825f021a091c9a18319054208cc39286ed0dca05ac2b7413b85ea097c285810d048e024c1038317063a04ec4b9823305364d0c9428319119a05c40ab8c3d111e427a0b8c29b04660bf434084331ef209ac9ca80ed02e2064c23041578132024c3a785f5035e18a439286b525f631e48e5849325a904ee121850b062e092c11a8687187a1a8441b8319119a234c81888db0f7e33b435a926109ca)))) (q (q (ReplayFast.packedGroup 6 0xdc20afc0671d6e068c28e414d83e23432099c05f09c6102a00bcbb7002d027604e81330af219940a690290c62003c316409d813a36a402c816304c217d4057814d02a20504014842d04ae4abc133873128010276130815f02a20504014809c82c709840af8151028200a40b1809d813a010c8b9843f08cd058e1308757029a05440a085f5005201646d4838d1cda058c1b580af04ce03348a9426789d24abc12483e5082d09860af814104c215342c1804300b207241c6426387d60092130c2371a1902263a1808882bf05342cf85790cca471c096815f0c5a17bc13081c90d0509862bc9047046e002c45e4133828202dc6d4813284bf05048b1806b018a39a4463825f0076071e19e81c684bf199400f812c838f07ec0d440b7838e02da12ec14b080e100433284d902ad03060a184d080d701ac060806b04ba37dc0d68dfe84bb01ac0f082011fa107a632d8659202d071e0e381a103d1071e0e381db00ca3f4a0e3c1c71fb109667cd8faf041a3eb20e3c1c71fd907a605b81e9041a3f3a12bc42d0491095697e82130b46014a001c003037d02de05b8fd71fa207747ef40b7816e3fac0e89000816f06b40ff8ff2802f02dc00b4107820e005a129c895002d0936138801684970a1c00b4095812a005a124cadd002d091e25c801680df01bc00b42438cc6005a120c8b1002d04fe09f8016811f023c00b42398932005a0c4c189002d07160e28016846f145c00b423588fa005a022c045002d08be4538016834f069c00b422d9242005a10fcc2b002d08666af801684270ee400b420b9a32005a103c8c9002d07f6428801683f333dc00b41f788ba005a0f8c8a9002d07ae4a9801683cf22ac00b41e38b7e005a0ebc593002d072e8c580168393255c00b41c39996005a0d7d037002d06ae6978016831f331c00b418b9a56005a0c2d1f1002d05f6286801682eb12d400b4171895e005a0b7c50f002d05ae3c5801682cb144400b41638f36005a0afc793002d056e3c3801682af14e400b41518a6a005a0a6c52f002d052e27a8016803f007c44e40c984e603247dc900c829314b400b41478b32030a0a2c0170a1e0164609848e8287051c00b41418a6e005a09dceaf1dc604747ef41398952005a09bc4b7002d04ce00b8537018902b6395872d015904b62f380070bbd04662dc8893104a08f2082c46b28ed03f674e80c481d322f400588c68187098c11340c183e6076c0328df2813b02740608d7f035630b2060c1f3034230d204ec1191861026618680e9026d00063998000804706c470b4007800e06cc0118fb4800f001c29b80c1000f06cc2e78099004615f42bc857b000e3cc4633809d019e11643198512800f3ec40038e71083d02662e785d3092e008c0d9857b1f66026407e80c30f0615fc01180050b9e079c0d985790af617542e9810504de056c13e82b705fa07e42fe84bb05ca0502082c57d0af2173c2228e6f083e033c79840998186008c0d9857d0baa026419185191a1a11ec3bd40fd804606cc2bc8fb08187173c2e980fd0a6e15ec2bc80c281fb15e42bd85cf0ba60304061c7a10f520bfc9c640c18366008c2be857b0baa3e6c7d680c3038e03047d240c39f363eb410c8de681333e6c7d281d71bcd01d6016836280d701ac7eb8df503d63f3a035c06b0432075c7f5406b9bfa071c702406388ee465a011c57d0af215ec2e785d5004601d450f806b03ce01941f481ad025a018c06081e680d701ac01185cf0baa01d450f857d0af6174c07e81050186033c04c40c3819e030a082c57f0afa15e44918f31022e082c59840c383ce030c09c40fd8baa15f401185cf03ce01ac0da853701fd01ae01185cf03ce15f42bd806b0183255c808406b8baa174c2e7857b0af215f42bf8023027601ac0f380c101fa14dc0d9810881fb079c0f98133033203f47958e7b0506081408240c18baa174c2e7857b0af215f40118075143e04ec0f980c10196248a060c5d51a52008c2e78075143e079c014857d0af2032c61c80c0827737ec09cc1e70a6e37dc0f7820b12ae2ff2099cf750a6e3dca096cff50a6e3ffa061c1e103e603fc29b8fd080eb15e42be85cf0046129c0f3406380ca080470c85371c1d008e2be85791ce2174c2ea80a914421754054825500c217542bc802300c606a4054820b00ea088c4ff40759f2a14dc7c34063804617542be85790185008e03080230baa02a42be857b0bfe19640d4814713fe0bcc11b833512ae20ac818851e80c3052c03040238baa02a40318023000e0fb2011c14b0045018e2be85791ce1008e00b85d5015215fc2be85790af6174c25381510272008c5048bc1001e399c1058b0d0a6e04cc19e4023894e143c09d800f1cce349c3c080a1035214dc09982d100c60ce40118117242a0cf441580752022082c21a812c82772a6488291c512ae2faa09cc5790afa129c2ea80a90afe15ec2e986590272088c0d480c39e62033c0d980c2827328245e0800f1cce082c5868537067a03f40678e0e826714dc067802281f32a0c07c8b8e8253068c094412d97f2340454b41299d72046c777411f89ae0ad208ccd7b0346364a087d035021b21d40d441099be23e8c1008fb4820f02a40c682790a6e4032082ce11200a068c10081e120323f8c8c28ff68203383c0f08ff481ff03fc0d681e11bf503fe70182011fa9) (q (ReplayFast.packedGroup 6 0x6c2238439089239a4015846b056a0acc08f887309de0b4c16a84e9269e19b200dc01b028205d407f803182ea00b609c8d0c803705040118175026e19bc00d859f1299006e0a0801b005a05d40cf402d8036008c0a08143027205d4224802d02c5006e011814102ea04140ba80cf01ba015c03e80330036193401d401b826e018401881750272030406680cf00ae46c403e801b006613e4022857902ed01160a78f7f1dd63a0c7278fd91f5e3ad404081d90aee0ad40db823f02c100ee0ef81a88063008c0a08770805f07447f8402d92723ada011c1410286018409b813902ea124c011802d005e00c4107818d15b100c60ba8137004605042f3900c805f179c06f8bcf15ae01b40c88e0701823baa016c06105ba179c0a18061005a179c7c28107044a268a016c269056a21cc7c28225005d008e09b81750bce050409c8023005a00c401d820f044a3e3a01dc139026e018416e403180c2050c01780a905b900be8828ae5238a2922016c13702ea179c0308493005a2b64569810715ad00b6030813702ea179c0a08143027201b401680a9041e2efc54080fb1c2a030477a402d82ea01b409b8061028604e42498bc5150a037c5e78127159206443ef8bd1005a40c49048acb1689008e09b81750bce05040308873056a008a016c13702ea179c0a0802d004700ac0a68022805b018415a88730a9e02f42f39022805705040308175026e04e401585e704d20b72015c175089205040a1813902c624e401a856b005603a43374025805a009409b8061028209a409c82dc805b04dc8c9820a8057112409b813902ea050c0a0846b02c624e401a812503ba07840bb8dea804b05043374023804606b40ff8fa880473e7c0ee8f98803b196c8e1401780b200d400b401188720112006cffb0346380a004c00d019a06ac00680cf001200d40088e6906e236a42a681fb01d6045c0d440199f0e07a48014011801a002400882e91a2100462168009001a00d402b807d002205fc05d802320f6060c0d88c131a2a05f4a69848b00a61ad42c18061019e306c0fd801901da031c00e40238012003400886c304990076085866b049d00460068009006a015c03e81b1182634540be842d019e3f6c09a818700a6160c0fd80c703510036004800d01a200ec8b9816f00520044686812f085a0e247348189118e0dc41b78153014632e483a8fef18f234f40df4011818a081c463400d801a102405f80b502de032c02f80790022050c03080090126055c01484e9109a08d485284311a52035c00c809d0f6e07bc085866b042a2d42006c0110196050c00480c50afa02e4105807906e2003411c809303ae3f142ce8882801b03142be8371010e003449c808903e6076c6e1811d1b9500460118009003a03142be80111862050c1058371046e003404981d725fa3f1499e86ed1105008e004801d018a15f40a1802306e2021c49c8093039602b412f4023841600766868011186630c400e40118022017c0a18023034600940158d29022236540498431026500ae065805f00f20024204802b0afa431411a402b8812032c02f80791b2a08d2012c0230196004402f807900120094049842d12d9009602f8d29071a04a42a6816f0229008e065801100be01e46be8d0d003b102411a4011801203142be801103c23df4011801d0b4200942f140239af6066c002805d0f95007600881e101960314011801d004b06cc7d6401d801200744a8888a803b07847be8e4d2006191c00e80050506080c44540238cca401a008c0c51fd6004408080230cca3fe2011c009018a15f42d085e303663e9a008c0cb0bea00248a08e69038d00260118009002200ac06780cd1c3a023473d8e8107d61f5c50f86591d12027474340098012008e0088025005a06840328011005e008c2d081b5276a178a011c0b70276169c0118f9e805f00c444d85731f3d00b601580db005e00b444d8258805f02dc08e82590e223b841068eea805b3ab41068eb480570044012c043013601aa004c01104ae002468685a703fa169c686801104ce34546868d7b1afa00b4774847f008a033c0028f7d200206747eb8577005625240128923013a0722016c0051efa40040ce8fd70aee00b40a7804d019e2ba401590dd01021fc43fb87b5235e02aa004c257031e07fc10281031a2a3d3c0168fb71a2a3d3c0a785a700b2226c0d887111d7201f487c8eef005e080c06a80091ca9040e008810304ad09762bb81d904c5081600880430137026c1338d0c831f095c0088d0d0b4e063c0fec2670085063e2d38d0d1ee63454795818f1fbe196c0678e47129608147f1418f8022099a06dc0110b4206d42b985e300624ed2008c0db019e004412b40db83fa036c0a5818f04b9095e8b1806a831f095c0be818f0cca39ba12bc0cf1a1a01aa0fec1fd01b5004606d825d002107f6008806a81b7036c0f3809d0cd5079e0b7809302ad072680d8fe503fe401a06dc043019e1f5a009c98b039e28fa008c59f002207c40e48257013a15ec014842d02fa024c1c485ed01c21a7433b848b1912036c03c93ad08cd004608180930b3e22f48088d2902de079c0fe801100163164051841322a64744124857b22da004ca38856e8207024c2cf82671a5205bc0ab91c70205099e0f891c70391085649c8b27178a08540dc42619dca06b4776416388d6) (ReplayFast.packedGroup 6 0x16004801500120504002800b00120504015400b8a82002a002c00902820014006819e802b0504002400d802e00540048141000a003200bc02d0011005600a857d0012006c2e38131027210e40a480170cca07340a188c71272002a00bc009028219b400ac009027200544638141027e002a00ac009026e46141054005800a00240a180cd004a00ec0478241077e0922002c01d0096005c0278015079a0074806859507923f746c7807700e601ec06780051ca50076067801f002e00541e48171079a01cc0a180cd02220074069804f00523f9c72d802707d60204021803304b5007e06680170022014400a83c9079a01dc039807b019e01e401a900d1fba3a147298595000b01141f383ef202600144278226800b40347c287bb111200142c28f390cde007a022c081004e15a47c28251107a210c3e987bb2556025c44481d5202648dc002403580a200740148fe71cb6009c1f580810106010c12d80f70067150c04840298b2a10541988042803b3a2c73c8e1f003a39f200bc01507860f241e68ff11ef63f547fd801d019e392a00ac00b029a005400b8359035a01742418f3f003603340cc80cf0091005e00a800b029a00a400b8033029a01546098044802b00d400a8fdc806b05340294017836a006a00acd8f005204dc00b8ff103e2005401a81551f69014e7f8800b03a2403478c8fb480970334742403b83e2347a012c1eb0017053401d800b03e2009406681ba80933f547f88f7b1cfe0974725403b83e2002c01480170076002400a8061019a06ec02940178012051400b403b805235d401d804583e200d60048035087201840a48053032e19c201dc0a3037a3eaa005c00b0b5200ae0a6800c8017002c70a85a1001638540048137025a00ac0a68e02805707c400a400b8012002c806802b08923ada015c03b0011002e004802b001600ee0cf8137012a0424114866c8017078400480110892002c10581e10892002c08d813700c602542248029194a012a005c8c7001607c408d88bd1d6100ae100800900ae11240af40119dda00ec0158ee5197632f402280491dce076c0088ef2809301242cf802b1dca011465e8cbb182e373c0f98ef3026e018c431804b81ca19b2024c04507ce00ac7728ef5034607740d08dcf1dce3bcc223913500b23bec77e81991df2159c37d85970c9e0462022c1750315010e02780c28057010c01d82010056373a021c0450092373c02183c11dce3be4025803b07ce051a024c03b008a0f340c5404583d60112021cef303d6019201dc1e703d600ec6e781a30402078477a8ee51dce07c4074403b83d600ec00b8ee5008a010c0248ecd00d2033c71140698aee0fac11e885b20ca01d201dcee7007607746888ef480873b4c3298ef8800704dc004807b0bba010c00180c480a704dc01480250872006c0a48141001a00d40388c13032e014a011c4c912fd005600a809f0cdd00560048373002a029c011401583ee002400d80ab0126052421c80070b8e04c42fa80af09d217bc14081cd014e411c33281431272112400a82db015a01f200ac009003602ac04981490872001c2e381310bea02bc27485ef0502073404682c7208e19940a189391cd211242238635002a3d1c059835300d102ce0fb80a7015b1bcc1458afc815702ac0044025804a0022053c37322c5027e0a08008810b263c0ca80a6805f091c030802f12fd019e076830102ce3662017c0b9005e02ec00480ad032a2a8405a928a805f02ec01780b9061e0bcc19b882f0fc620b481a81950012261405a8067013e02141c28410813f10b407680b30246090c4c1847912f902164a1817b021e260a033c42d0126002405b80d10d02019c039845708a601e407383671d920952017c0b9017625ec34382f3061e0024095898503e20cdc4169035106e50ac87280b7097a260c2fa80cf048a4dc41b2809f005e3d744be822b09ce021205dc0090112263a05cc1f7131502d61258171017202d469940b983ee050c4c58171028602b4065830f066e20b481a8093085a02dc340868704724dc422b897b130603b40c9810e816f02b487287530bea13c48dc8982816b04f44c640ad814206144874085829605f404240ab828219b2054c38701f1028e1e5801b0011016602c8f48813b05940ad822e813705d40e1406b87a201aa023c1b9008e3a8204ac59f025900de01b80ef014502360ba9172811305ac0b281f8810f13c4512407d8ab605747a382cf0a9101b61798a3e80bf10bc33b824280bb3fc47fd81ff1fa9015e6fd81a31fcd01363eb80cb035500ae06681aa804b00ac01240459dda07fc77a40258282009201dc2611dcd00be09c80428057050401d81ad03fe3fea012c21f005e4032011c141033d0036012800d0046078470a4025a01a3fc40f68e0a80470774006401b826e05d40a4801b00c20504011802b088e1124012804d0bce19b441f8044809b006c0ba8029012a05d409c813700360504015802500c201340148449088e052468b811f05a60394029c0c905b9013600d802b004a11242238023028201840a481370ce24fe4022cc751a2e039416a811e8077087c019cfd503ba3f9a018c2dd044606a2015c01b0fae008e018801b0196052431b401b827205d40a080230036002c33782c72519006e00d8175157d006e011814100c2052409b81750126))) (q (ReplayFast.packedGroup 5 0x104007c029148500360018017000200ac010800d29aa06a4818800f1056009c17789e7003635044d24027802e0004010800d0352003c284802b0006009c0f1803913f1009e000802129aa1fb447290311056005c00681a9001e142401580031486082411d8fcd1a8214ac013817f13a500860158003026e094c5164003800600ac016400380c20084016874d000500b600b802100020184016893f0352003c3d18a3f14864d0c0f88a2c805b002c000801f105640c4a6a88310ffa20b440088db002e00840308143145a147c0c08a2b120e003c62e9391191a490c05081a9006227c407a80a5139618040bf8325042226740e085b1034a07940ac80b08043005c000800b004a00b451691c529aa0284818882b004100b6005802b802e007c0a1802b105620b48189035264e147a015cb750001005e030801700160b7200bc00100c228141868137002e278c04e8a3d005605f458a8e6480570184502801713c60bbc0154017805a04dc0008041002d00b60308a05024228ec179802b80024714514401180c2050c02081e302b602a40898010801700140b8837d082203340058d32805300040d38004804f2b345618ad102da2b1a012c09b0009000e3d181f08003007c0a1800502ea00bc012898913060004007890f131a369c46c87c31a8236ac627897512fa05fc4bc40018286007c4c1800502ea00bc4c48025012602840d48601044602bc000800313160cec4169035264e26340e1938f010a01bc2c19008800700040d48143003e260c0028175005e26240128093043204844c7898d061e13c48df400182860004001898a80030014000807b004a007c0a18175005e26240d482230142260c19d882d206a4c9c4c681c3010a10b4393837d0015000e002800100f6050c0ba802f131200940d48223003e000c2ee82a5008e03f401b84248003050c4bd81a9000a05d40178989000225d2012c14300c225fa010c33b043a48244e9401f800a0d94026401b8556000a00bc0210009005671881f4801b142407d80988017104400b80c500d6050c02d8015003a044404980e308ae002c38f81ca80170034062800b018a01ac2be931c801b005c0a1801b000a03142e485db0bba005c006401d83ae005e00b815103cd005e2088017090205f402d80c500d615f40028de90262138c274808b09c215f40028de900be3f14070401780b60314035857d000a37a40988143022240ec04980e300be115c070919502ca0f8c00b401b82264cf40718ec4802f044404980f0802b00fc0b48178801b01848d580c500d615f40b790292166055c11887a28017168400285db082202fc8ec400982ea) (q (ReplayFast.packedGroup 4 0x5d40448001105620b468090351486289461784f10bea4b2c34081af01da019c067817b070a00748f4400d800600141328007011200040058a2d0a4e28bc5ba850b056220ac35a903128e2323405288fe8017002400380050006022400091c5268636d2004c00502ea001c00181f7011200040a18009148228ac07d82470025002600281750002001c186800303ee02240be81c5085a01b419b882b1a022902003c005000607dc044800100c2282c503934300522802001c01f00c2000c4ff80170002050c00280071416069c50080230dea4d0c97b8c1d0fce281c4f589c5206a04dc1298325017e282483a810c800f002c00b801f00c2000c4ff800713b200240e18a0927f623348188011140e000450081d315961ad479489c4800f00140ba800300c20044503800b140212740a18023002e001c089803c800f002c00180610022281c00f8a01093a27fc00b8025141217f405781650e8e00141948233001a0c048208cf324662714049800708ea18b42c28015086205cc0b380d8800f0ca40b28003002e018400c8f872606086c13d8007132d003600f8061000627fc00b8a090bfa06a42a78f870442085c24889968007005c000801f061a000c00680410042009c5128087066617f416489a7003627a2013c02900190086001800d045a) (ReplayFast.packedGroup 3 0xc0028175048e00240d4800701420004002800301124a74416800b148640d400280030112007c43a8a248017000400380090142007c94e882b2062002c0d4850b05624e4435a80f30426003403f8a1a801b002c5164009801a002c0078009000a05d40038001145a279c0be842d0fe90026000850b000e007c004814305e62dd40e782b1105620b407986b5206240d4109851f2856277a007c007003e0024002800301120004007808716e627a2007c00500060224521400d801a001c0028003011200040088b75001d0046006842d02fa000c0028007003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35765 : (runProg 6 (evenMask 217) (s35765,get4 s35765 0) p35765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h64 h72 h76 h78 h80 h83 h88 h103 h104 h106 h119
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s35765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R Z7797 u104 104),(R u1 Z3 1)⟩,⟨(R Z1147 u88 88),(R (R Z5142 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1972 u104 104),Z5863,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2750,Z6850,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1385 u19 19) u28 28),Z5259,(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨Z2231,(R Z6100 u64 64),Z2231,Z2231⟩,⟨Z2946,(R Z7145 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z550,(R (R Z4152 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1531 93),Z5438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z6470 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3066,(R Z7502 u88 88),Z3066,Z3066⟩⟩,⟨⟨(R u83 Z968 83),(R (R Z5063 u14 14) u78 78),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨(R u103 Z1798 103),Z5638,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2553 113),(R Z6608 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3293,(R (R Z7662 u88 88) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z7835,(R u1 Z38 1)⟩,⟨Z1214,(R (R Z5162 u14 14) u78 78),Z1214,Z1214⟩,⟨(R Z2051 u39 39),(R Z5984 u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2775,Z6918,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z289 72),Z3818,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1444,Z5301,Z1444,Z1444⟩,⟨(R u12 Z2260 12),Z6214,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u106 Z2984 106),(R (R Z7227 u28 28) u88 88),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u12 Z580 12),Z4215,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1582 93),Z5477,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2456 u64 64),(R (R Z6504 u28 28) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3090,(R (R Z7518 u28 28) u119 119),Z3090,Z3090⟩⟩,⟨⟨Z1008,(R (R Z5084 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1827,Z5677,Z1827,Z1827⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z6652 u64 64),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3311,(R Z7692 u28 28),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,(R (R Z5191 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u106 Z2171 106),Z6018,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2802,(R Z6987 u28 28),Z2802,Z2802⟩⟩,⟨⟨(R u103 Z342 103),Z3858,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1473 29),Z5323,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),(R Z6356 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3009,(R Z7309 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z757 80),Z4399,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1644 80),Z5531,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2493 49),(R Z6540 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7539 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1042,(R (R Z5102 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1852,Z5722,Z1852,Z1852⟩,⟨Z2654,(R Z6753 u28 28),Z2654,Z2654⟩,⟨Z3335,(R (R Z7723 u28 28) u119 119),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3696,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1348,Z5226,Z1348,Z1348⟩,⟨Z2197,Z6066,Z2197,Z2197⟩,⟨(R Z2865 u64 64),(R Z7083 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1494 93),Z5379,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z6388 u119 119),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3037,(R Z7354 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z908,Z4608,Z908,Z908⟩,⟨(R Z1736 u42 42),Z5582,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6572 u104 104),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3208,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z1117,(R (R Z5122 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z5784,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2676,(R (R Z6828 u64 64) u88 88),Z2676,Z2676⟩,⟨Z3433,Z7749,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R Z7803 u104 104),(R u1 Z18 1)⟩,⟨(R Z1170 u19 19),(R (R Z5146 u14 14) u78 78),(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨(R u103 Z2016 103),Z5868,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2757,(R Z6858 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u83 Z1394 83),Z5272,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2237,Z6148,Z2237,Z2237⟩,⟨(R Z2967 u42 42),(R Z7157 u64 64),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z556,(R (R Z4167 u14 14) u78 78),Z556,Z556⟩,⟨(R u29 Z1554 29),Z5450,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R (R Z6478 u88 88) u119 119),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7506 u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u83 Z972 83),(R (R Z5069 u14 14) u78 78),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨(R u103 Z1809 103),Z5646,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2557 113),(R (R Z6616 u104 104) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3297,(R (R Z7672 u64 64) u88 88),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1226 u8 8),(R (R Z5179 u14 14) u78 78),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5992,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2779,Z6949,Z2779,Z2779⟩⟩,⟨⟨(R Z321 u8 8),Z3824,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1452,Z5305,Z1452,Z1452⟩,⟨(R u106 Z2269 106),Z6238,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u106 Z2988 106),(R Z7241 u28 28),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4231,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1592 93),Z5499,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6512 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3094,(R Z7523 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z1015 u28 28),(R (R Z5088 u14 14) u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1831,Z5698,Z1831,Z1831⟩,⟨Z2628,(R Z6672 u64 64),Z2628,Z2628⟩,⟨Z3315,(R Z7699 u28 28),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1329 u28 28),Z5199,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2177 106),(R Z6026 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2841,Z7004,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z380 72),Z3866,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1478 29),Z5342,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2306 45),Z6364,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3017,Z7313,Z3017,Z3017⟩⟩,⟨⟨(R u80 Z813 80),Z4553,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5548,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2503 49),Z6548,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7543 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z5742,Z1859,Z1859⟩,⟨Z2664,(R Z6768 u28 28),Z2664,Z2664⟩,⟨Z3352,(R (R Z7727 u28 28) u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3719,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1354,Z5237,Z1354,Z1354⟩,⟨Z2210,Z6074,Z2210,Z2210⟩,⟨(R (R Z2888 u88 88) u119 119),(R Z7087 u104 104),(R (R Z2888 u88 88) u119 119),(R (R Z2888 u88 88) u119 119)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4123 u14 14) u78 78),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1498 93),Z5386,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R Z6398 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,(R Z7370 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z923,Z4619,Z923,Z923⟩,⟨(R u106 Z1753 106),Z5586,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2525 49),Z6580,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3233 u64 64),(R (R (R Z7639 u28 28) u88 88) u119 119),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1127,(R (R Z5126 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1936,Z5804,Z1936,Z1936⟩,⟨Z2680,(R Z6832 u28 28),Z2680,Z2680⟩,⟨Z3463,Z7761,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R Z7810 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z1198 u88 88) u119 119),(R (R Z5152 u14 14) u78 78),(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨(R (R (R u103 Z2026 103) u104 104) u119 119),Z5872,(R (R (R u103 Z2026 103) u104 104) u119 119),(R (R (R u103 Z2026 103) u104 104) u119 119)⟩,⟨Z2764,(R Z6865 u119 119),Z2764,Z2764⟩⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,⟨(R u83 Z1401 83),Z5276,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2241,Z6170,Z2241,Z2241⟩,⟨(R Z2972 u42 42),(R Z7177 u28 28),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4175 u14 14) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1564 29),Z5464,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),(R Z6486 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3082,(R Z7510 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R (R Z5073 u14 14) u78 78),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1819,Z5658,Z1819,Z1819⟩,⟨(R u49 Z2576 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3301,(R (R Z7678 u88 88) u119 119),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1278,(R (R Z5183 u14 14) u78 78),Z1278,Z1278⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6002,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2783,Z6953,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z328 72),Z3830,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1463 u76 76),Z5309,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2274,(R Z6262 u104 104),Z2274,Z2274⟩,⟨(R u106 Z2992 106),(R Z7264 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z724,Z4252,Z724,Z724⟩,⟨Z1606,Z5503,Z1606,Z1606⟩,⟨Z2473,(R (R Z6520 u28 28) u119 119),Z2473,Z2473⟩,⟨Z3098,(R Z7527 u119 119),Z3098,Z3098⟩⟩,⟨⟨(R u83 Z1023 83),(R (R Z5092 u14 14) u78 78),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1835,Z5702,Z1835,Z1835⟩,⟨Z2646,Z6682,Z2646,Z2646⟩,⟨Z3319,(R (R Z7707 u28 28) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3652,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1336,Z5212,Z1336,Z1336⟩,⟨(R u106 Z2182 106),Z6038,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2847,(R Z7011 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3875,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1486 93),Z5361,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R Z6372 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3028,(R Z7336 u88 88),Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4568,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5573,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6556 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3180 u64 64),Z7547,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z5112 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u104 104),Z5749,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2668,(R Z6794 u88 88),Z2668,Z2668⟩,⟨Z3372,Z7734,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3729,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1358,Z5248,Z1358,Z1358⟩,⟨Z2214,Z6082,Z2214,Z2214⟩,⟨(R (R Z2892 u88 88) u104 104),Z7093,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4132 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1502 29),Z5411,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),(R Z6454 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3047,(R Z7379 u119 119),Z3047,Z3047⟩⟩,⟨⟨Z927,Z4692,Z927,Z927⟩,⟨Z1761,Z5612,Z1761,Z1761⟩,⟨(R u49 Z2529 49),(R Z6588 u119 119),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3244,(R (R Z7644 u88 88) u104 104),Z3244,Z3244⟩⟩,⟨⟨Z1139,(R (R Z5132 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1945,Z5811,Z1945,Z1945⟩,⟨(R u113 Z2714 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3488,(R (R Z7775 u64 64) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3566,(R Z7819 u119 119),(R (R u65 Z34 65) u81 81)⟩,⟨Z1206,(R (R Z5156 u14 14) u78 78),Z1206,Z1206⟩,⟨Z2041,Z5962,Z2041,Z2041⟩,⟨Z2771,(R Z6877 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z276 72),Z3801,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1409,Z5283,Z1409,Z1409⟩,⟨Z2250,(R Z6192 u28 28),Z2250,Z2250⟩,⟨(R u106 Z2978 106),Z7205,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z564,(R (R Z4183 u14 14) u78 78),Z564,Z564⟩,⟨(R u29 Z1568 29),Z5470,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6496 u28 28),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3086,(R (R Z7514 u28 28) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z989,(R (R Z5078 u14 14) u78 78),Z989,Z989⟩,⟨Z1823,Z5670,Z1823,Z1823⟩,⟨(R u49 Z2587 49),(R Z6638 u119 119),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3305,(R Z7688 u28 28),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),(R (R Z5187 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2164 106),Z6010,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2789,(R Z6973 u88 88),Z2789,Z2789⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3848,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1469 29),Z5314,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2282 106),(R Z6278 u119 119),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3004,Z7272,Z3004,Z3004⟩⟩,⟨⟨(R Z748 u16 16),Z4332,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5521,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2482 u104 104),(R (R Z6532 u28 28) u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3102,Z7532,Z3102,Z3102⟩⟩,⟨⟨Z1030,(R (R Z5098 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1839,Z5712,Z1839,Z1839⟩,⟨Z2650,(R Z6694 u119 119),Z2650,Z2650⟩,⟨Z3327,(R (R Z7717 u28 28) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,Z5220,Z1344,Z1344⟩,⟨(R u106 Z2186 106),(R Z6058 u28 28),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2856,(R Z7021 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z421 1),Z3879,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1490 93),Z5370,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3032,(R Z7346 u28 28),Z3032,Z3032⟩⟩,⟨⟨Z895,Z4588,Z895,Z895⟩,⟨Z1712,Z5578,Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6564,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3196,(R Z7562 u119 119),Z3196,Z3196⟩⟩,⟨⟨Z1107,(R (R Z5116 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1871,Z5776,Z1871,Z1871⟩,⟨Z2672,(R (R Z6818 u28 28) u88 88),Z2672,Z2672⟩,⟨Z3385,(R Z7742 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z183,Z3758,Z183,Z183⟩,⟨(R (R Z1381 u19 19) u28 28),Z5255,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨Z2222,Z6090,Z2222,Z2222⟩,⟨(R u113 Z2927 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4139 u14 14) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1509 29),Z5428,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6462 u88 88) u104 104),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3052,(R (R Z7394 u64 64) u119 119),Z3052,Z3052⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z5059 u14 14) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1788 u39 39),Z5616,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2549 113),(R Z6600 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3261 u119 119),(R Z7655 u88 88),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5136 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,Z5815,Z1967,Z1967⟩,⟨Z2742,Z6842,Z2742,Z2742⟩,⟨Z3496,(R Z7781 u64 64),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,(R Z7798 u104 104),(R u1 Z6 1)⟩,⟨Z1148,(R (R Z5143 u14 14) u78 78),Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z5864,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2751,(R Z6855 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u83 Z1388 83),Z5262,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2233,(R Z6122 u88 88),Z2233,Z2233⟩,⟨Z2947,(R Z7146 u104 104),Z2947,Z2947⟩⟩,⟨⟨Z551,(R (R Z4155 u14 14) u78 78),Z551,Z551⟩,⟨(R u93 Z1533 93),Z5439,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),(R Z6472 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3073 u64 64),(R Z7503 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u83 Z969 83),(R (R Z5064 u14 14) u78 78),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1799,Z5643,Z1799,Z1799⟩,⟨(R u113 Z2554 113),(R Z6610 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3294,(R (R (R Z7663 u88 88) u104 104) u119 119),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z7836 u64 64),(R u1 Z39 1)⟩,⟨Z1216,(R (R Z5163 u14 14) u78 78),Z1216,Z1216⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5986 u28 28),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2776,(R Z6931 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R Z298 u78 78),Z3820,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1446,Z5302,Z1446,Z1446⟩,⟨(R u12 Z2261 12),(R Z6218 u119 119),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2985,(R Z7231 u88 88),Z2985,Z2985⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4216,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1583 93),Z5478,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2457 u16 16),(R Z6506 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3091,(R Z7519 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R (R Z1010 u19 19) u28 28),(R (R Z5085 u14 14) u78 78),(R (R Z1010 u19 19) u28 28),(R (R Z1010 u19 19) u28 28)⟩,⟨Z1828,Z5678,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6654,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3312,(R (R Z7696 u28 28) u64 64),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨Z1317,(R (R Z5192 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u106 Z2174 106),Z6020,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2809,(R (R Z6991 u28 28) u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u103 Z344 103),Z3859,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1475 29),Z5325,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2301 45),(R Z6358 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3011,Z7310,Z3011,Z3011⟩⟩,⟨⟨Z776,Z4476,Z776,Z776⟩,⟨(R u80 Z1648 80),Z5537,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2498 49),Z6542,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7540 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5103 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,Z5738,Z1853,Z1853⟩,⟨Z2659,Z6755,Z2659,Z2659⟩,⟨Z3339,(R Z7724 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,Z5230,Z1349,Z1349⟩,⟨Z2198,Z6068,Z2198,Z2198⟩,⟨(R Z2866 u64 64),(R Z7084 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),Z5380,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6390,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3038,Z7356,Z3038,Z3038⟩⟩,⟨⟨Z920,Z4612,Z920,Z920⟩,⟨(R Z1737 u42 42),Z5583,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2522,Z6574,Z2522,Z2522⟩,⟨Z3209,(R (R Z7636 u28 28) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z1118,(R (R Z5123 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5785,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2677,(R Z6829 u28 28),Z2677,Z2677⟩,⟨Z3434,(R Z7750 u119 119),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R (R Z7804 u104 104) u119 119),(R u65 Z19 65)⟩,⟨Z1172,(R (R Z5147 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u103 Z2021 103),Z5869,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2759,(R (R Z6862 u64 64) u104 104),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z233 65),Z3771,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u83 Z1395 83),Z5273,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2238,Z6150,Z2238,Z2238⟩,⟨Z2968,(R Z7162 u64 64),Z2968,Z2968⟩⟩,⟨⟨Z557,(R (R Z4169 u14 14) u78 78),Z557,Z557⟩,⟨(R u29 Z1555 29),Z5453,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),(R (R Z6480 u88 88) u119 119),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7507 u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u83 Z979 83),(R (R Z5070 u14 14) u78 78),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R u103 Z1810 103),Z5647,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2558 113),(R Z6620 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3298,(R Z7673 u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1227 u8 8),(R (R Z5180 u14 14) u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2107 u42 42),Z5996,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2780,Z6950,Z2780,Z2780⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3825,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1454,Z5306,Z1454,Z1454⟩,⟨(R u106 Z2270 106),(R Z6246 u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2989 106),(R (R Z7247 u28 28) u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4239,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z5500,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6514 u28 28),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3095,Z7524,Z3095,Z3095⟩⟩,⟨⟨(R u83 Z1017 83),(R (R Z5089 u14 14) u78 78),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1832,Z5699,Z1832,Z1832⟩,⟨Z2633,(R Z6674 u119 119),Z2633,Z2633⟩,⟨Z3316,(R (R Z7704 u28 28) u64 64),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1330 u28 28),Z5203,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2178 106),(R Z6028 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2843,(R Z7008 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3868,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1483 29),Z5347,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z6366,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3018,Z7314,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4556,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5549,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6550,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7544 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z5743,Z1860,Z1860⟩,⟨Z2665,Z6770,Z2665,Z2665⟩,⟨Z3353,(R (R (R Z7729 u28 28) u64 64) u119 119),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3722,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1355,Z5242,Z1355,Z1355⟩,⟨Z2211,Z6076,Z2211,Z2211⟩,⟨(R (R (R Z2889 u88 88) u104 104) u119 119),Z7089,(R (R (R Z2889 u88 88) u104 104) u119 119),(R (R (R Z2889 u88 88) u104 104) u119 119)⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z4124 u14 14) u78 78),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1499 93),Z5404,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,(R Z6400 u64 64),Z2329,Z2329⟩,⟨Z3044,(R Z7371 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z924,Z4679,Z924,Z924⟩,⟨(R u106 Z1755 106),Z5593,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2526 49),Z6582,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3234 u64 64),(R (R Z7640 u28 28) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1128,(R (R Z5127 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1937,Z5805,Z1937,Z1937⟩,⟨(R u49 Z2682 49),(R Z6833 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3464,(R Z7769 u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,(R (R Z7811 u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z1202,(R (R Z5153 u14 14) u78 78),Z1202,Z1202⟩,⟨(R (R (R u103 Z2027 103) u104 104) u119 119),Z5954,(R (R (R u103 Z2027 103) u104 104) u119 119),(R (R (R u103 Z2027 103) u104 104) u119 119)⟩,⟨Z2768,(R Z6868 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z257,Z3795,Z257,Z257⟩,⟨(R u83 Z1403 83),Z5279,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨Z2973,(R Z7180 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4176 u14 14) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1565 29),Z5467,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6490 u64 64) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3083,(R (R Z7511 u64 64) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R (R Z5074 u14 14) u78 78),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1820,Z5659,Z1820,Z1820⟩,⟨(R u49 Z2577 49),Z6630,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3302,(R Z7680 u88 88),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),(R (R Z5184 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6004,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2784,(R Z6955 u119 119),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z329 72),Z3842,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1464 u76 76),Z5310,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2276,Z6270,Z2276,Z2276⟩,⟨Z2994,(R Z7265 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R Z745 u16 16),Z4273,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5505,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u80 Z2474 80),(R Z6524 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3099,Z7528,Z3099,Z3099⟩⟩,⟨⟨(R u83 Z1024 83),(R (R Z5093 u14 14) u78 78),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1836,Z5705,Z1836,Z1836⟩,⟨Z2647,Z6684,Z2647,Z2647⟩,⟨Z3321,(R (R Z7709 u28 28) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3660,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,Z5213,Z1341,Z1341⟩,⟨(R u106 Z2183 106),Z6046,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2850,(R (R Z7015 u64 64) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨(R u93 Z1487 93),Z5364,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6374,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3029,(R (R Z7342 u64 64) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4575,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5574,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6558,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3181 u64 64),(R Z7553 u119 119),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1091 u81 81),(R (R Z5113 u14 14) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1867 u104 104),Z5757,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2669,(R Z6795 u28 28),Z2669,Z2669⟩,⟨Z3375,Z7735,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3733,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1359,Z5249,Z1359,Z1359⟩,⟨Z2217,Z6084,Z2217,Z2217⟩,⟨(R u49 Z2895 49),(R Z7108 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,(R (R Z4135 u14 14) u78 78),Z512,Z512⟩,⟨(R u29 Z1504 29),Z5412,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6456 u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3048,(R Z7382 u64 64),Z3048,Z3048⟩⟩,⟨⟨Z929,Z4716,Z929,Z929⟩,⟨Z1765,Z5613,Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z6592,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3258 u119 119),(R Z7645 u88 88),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z1140,(R (R Z5133 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1948,Z5812,Z1948,Z1948⟩,⟨(R Z2731 u119 119),Z6839,(R Z2731 u119 119),(R Z2731 u119 119)⟩,⟨Z3489,Z7776,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3572,(R Z7822 u64 64),Z35⟩,⟨Z1208,(R (R Z5159 u14 14) u78 78),Z1208,Z1208⟩,⟨Z2042,Z5974,Z2042,Z2042⟩,⟨Z2772,Z6887,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z277 72),Z3811,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1440,Z5284,Z1440,Z1440⟩,⟨(R u12 Z2251 12),Z6194,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2979,Z7206,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4184 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1569 29),Z5471,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6498 u28 28),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3087,(R Z7515 u28 28),Z3087,Z3087⟩⟩,⟨⟨Z1001,(R (R Z5079 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1824,Z5671,Z1824,Z1824⟩,⟨(R u49 Z2589 49),Z6644,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3307,(R (R Z7689 u28 28) u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2165 106),Z6012,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2791,(R (R Z6974 u88 88) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u72 Z334 72),Z3850,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1470 29),Z5317,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2293 u76 76),(R Z6290 u64 64),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3005,(R Z7282 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z750,Z4336,Z750,Z750⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5527,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2490 49),Z6534,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3103,Z7533,Z3103,Z3103⟩⟩,⟨⟨Z1031,(R (R Z5099 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1846,Z5714,Z1846,Z1846⟩,⟨Z2651,(R Z6708 u64 64),Z2651,Z2651⟩,⟨Z3328,(R Z7718 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1345,Z5221,Z1345,Z1345⟩,⟨(R u106 Z2187 106),(R Z6060 u28 28),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2859,(R Z7026 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),Z5373,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3033,(R Z7347 u28 28),Z3033,Z3033⟩⟩,⟨⟨Z897,Z4599,Z897,Z897⟩,⟨(R Z1733 u42 42),Z5579,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2515 113),(R Z6566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3205,Z7564,Z3205,Z3205⟩⟩,⟨⟨Z1108,(R (R Z5117 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u45 Z1879 45),Z5780,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2673,(R Z6819 u88 88),Z2673,Z2673⟩,⟨Z3388,(R Z7743 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3759,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1382 u19 19) u28 28),Z5256,(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨Z2223,Z6092,Z2223,Z2223⟩,⟨(R u113 Z2933 113),Z7130,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4143 u14 14) u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1527 93),Z5430,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6464 u88 88) u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3054,(R Z7396 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5060 u14 14) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1789,Z5620,Z1789,Z1789⟩,⟨(R u113 Z2550 113),(R Z6602 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3263 u119 119),(R (R Z7659 u64 64) u88 88),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5137 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1968,Z5855,Z1968,Z1968⟩,⟨Z2743,(R Z6847 u64 64),Z2743,Z2743⟩,⟨Z3510,(R Z7786 u64 64),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3531,(R (R Z7799 u104 104) u119 119),(R u1 Z10 1)⟩,⟨Z1158,(R (R Z5144 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1975,Z5865,Z1975,Z1975⟩,⟨Z2752,(R Z6856 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1389,Z5264,Z1389,Z1389⟩,⟨Z2235,Z6132,Z2235,Z2235⟩,⟨Z2953,(R (R Z7151 u64 64) u104 104),Z2953,Z2953⟩⟩,⟨⟨Z554,(R (R Z4156 u14 14) u78 78),Z554,Z554⟩,⟨(R u93 Z1535 93),Z5445,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),(R Z6474 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7504 u88 88) u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u83 Z970 83),(R (R Z5067 u14 14) u78 78),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1800,Z5644,Z1800,Z1800⟩,⟨(R u113 Z2555 113),(R Z6612 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3295,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R Z7844 u119 119),(R u1 Z41 1)⟩,⟨Z1219,(R (R Z5164 u14 14) u78 78),Z1219,Z1219⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5988 u28 28),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2777,(R Z6947 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z300,Z3822,Z300,Z300⟩,⟨Z1448,Z5303,Z1448,Z1448⟩,⟨(R u12 Z2262 12),(R Z6230 u64 64),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u106 Z2986 106),(R Z7239 u28 28),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4219,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1590 93),Z5494,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6508 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3092,(R (R Z7521 u28 28) u64 64),Z3092,Z3092⟩⟩,⟨⟨(R (R Z1011 u19 19) u28 28),(R (R Z5086 u14 14) u78 78),(R (R Z1011 u19 19) u28 28),(R (R Z1011 u19 19) u28 28)⟩,⟨Z1829,Z5679,Z1829,Z1829⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6656,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3313,(R (R Z7697 u28 28) u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨Z1327,Z5196,Z1327,Z1327⟩,⟨(R u106 Z2175 106),Z6022,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2810 u39 39),(R Z6993 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z345 103),Z3860,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1476 29),Z5335,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2302 45),(R Z6360 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3012,Z7311,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4477,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1651 80),Z5538,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2499 49),Z6544,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7541 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5104 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1854,Z5739,Z1854,Z1854⟩,⟨Z2660,(R Z6756 u104 104),Z2660,Z2660⟩,⟨Z3341,(R Z7725 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3716,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1350,Z5231,Z1350,Z1350⟩,⟨Z2199,(R Z6070 u104 104),Z2199,Z2199⟩,⟨Z2877,Z7085,Z2877,Z2877⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨(R u93 Z1496 93),Z5384,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6394,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3041,(R Z7361 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z921,Z4615,Z921,Z921⟩,⟨(R u106 Z1749 106),Z5584,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2523 49),Z6576,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R (R Z7637 u28 28) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z1119,(R (R Z5124 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5786,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2678,(R Z6830 u28 28),Z2678,Z2678⟩,⟨Z3460,(R Z7753 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R (R Z7807 u64 64) u104 104),(R u65 Z21 65)⟩,⟨(R u83 Z1186 83),(R (R Z5148 u14 14) u78 78),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u119 119),Z5870,(R (R (R u103 Z2024 103) u104 104) u119 119),(R (R (R u103 Z2024 103) u104 104) u119 119)⟩,⟨Z2762,Z6863,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1396,Z5274,Z1396,Z1396⟩,⟨Z2239,(R Z6154 u119 119),Z2239,Z2239⟩,⟨(R Z2969 u42 42),Z7165,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z558,(R (R Z4171 u14 14) u78 78),Z558,Z558⟩,⟨(R u29 Z1556 29),Z5455,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R Z6482 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3079,(R (R Z7508 u88 88) u119 119),Z3079,Z3079⟩⟩,⟨⟨(R u83 Z980 83),(R (R Z5071 u14 14) u78 78),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1815,Z5653,Z1815,Z1815⟩,⟨Z2574,(R Z6624 u104 104),Z2574,Z2574⟩,⟨Z3299,(R (R Z7674 u88 88) u119 119),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,(R (R Z5181 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5998 u104 104),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2781,(R Z6951 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3826,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1457,Z5307,Z1457,Z1457⟩,⟨(R u106 Z2271 106),(R Z6252 u28 28),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2990,(R Z7249 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4243,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z5501,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2468 80),(R Z6516 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3096,Z7525,Z3096,Z3096⟩⟩,⟨⟨(R u83 Z1018 83),(R (R Z5090 u14 14) u78 78),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1833,Z5700,Z1833,Z1833⟩,⟨Z2641,Z6678,Z2641,Z2641⟩,⟨Z3317,(R (R Z7705 u28 28) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1333 u28 28),Z5206,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2179 106),Z6034,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2844,(R Z7009 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3873,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1484 93),Z5350,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6368,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3023,(R Z7319 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4565,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5554,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3158,(R (R Z7545 u64 64) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z5746,Z1864,Z1864⟩,⟨Z2666,(R Z6771 u104 104),Z2666,Z2666⟩,⟨Z3357,(R (R Z7731 u28 28) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3724,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1356,Z5246,Z1356,Z1356⟩,⟨Z2212,Z6078,Z2212,Z2212⟩,⟨(R (R (R Z2890 u88 88) u104 104) u119 119),Z7090,(R (R (R Z2890 u88 88) u104 104) u119 119),(R (R (R Z2890 u88 88) u104 104) u119 119)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4127 u14 14) u78 78),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1500,Z5408,Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R (R Z6450 u28 28) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3045,(R (R Z7376 u64 64) u104 104),Z3045,Z3045⟩⟩,⟨⟨Z925,Z4683,Z925,Z925⟩,⟨(R u106 Z1756 106),Z5598,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2527 49),Z6584,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3235 u64 64),(R (R Z7641 u28 28) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1131,(R (R Z5128 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1940,Z5807,Z1940,Z1940⟩,⟨Z2705,(R Z6834 u28 28),Z2705,Z2705⟩,⟨Z3465,(R Z7770 u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R (R (R Z7814 u64 64) u104 104) u119 119),(R u65 Z27 65)⟩,⟨Z1203,(R (R Z5154 u14 14) u78 78),Z1203,Z1203⟩,⟨(R (R (R u103 Z2028 103) u104 104) u119 119),Z5956,(R (R (R u103 Z2028 103) u104 104) u119 119),(R (R (R u103 Z2028 103) u104 104) u119 119)⟩,⟨Z2769,(R Z6873 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3799,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u83 Z1404 83),Z5281,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2248,Z6180,Z2248,Z2248⟩,⟨(R u106 Z2975 106),(R Z7203 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4179 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),Z5468,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3084,(R Z7512 u28 28),Z3084,Z3084⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R (R Z5075 u14 14) u78 78),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1821,Z5667,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6632,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3303,(R (R Z7681 u64 64) u88 88),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6006,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2785,Z6957,Z2785,Z2785⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3843,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1465 u76 76),Z5311,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u106 Z2279 106),Z6272,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2999,(R Z7266 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z4280,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5508,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u80 Z2477 80),(R Z6528 u28 28),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3100,Z7529,Z3100,Z3100⟩⟩,⟨⟨(R u83 Z1025 83),(R (R Z5096 u14 14) u78 78),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1837,Z5707,Z1837,Z1837⟩,⟨Z2648,(R Z6688 u64 64),Z2648,Z2648⟩,⟨Z3325,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1342,Z5216,Z1342,Z1342⟩,⟨(R u106 Z2184 106),Z6048,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2852,Z7016,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),Z5368,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6376,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3030,(R Z7344 u28 28),Z3030,Z3030⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5575,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6560,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3182 u64 64),(R Z7556 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1095,(R (R Z5114 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1869 u104 104),Z5758,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2670,(R Z6798 u104 104),Z2670,Z2670⟩,⟨Z3382,(R Z7740 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3735,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨Z2219,(R Z6086 u119 119),Z2219,Z2219⟩,⟨(R u49 Z2907 49),(R (R Z7110 u88 88) u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4136 u14 14) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1505 29),Z5422,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z6458 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3049,(R Z7387 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5057 u14 14) u78 78),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1786 u39 39),Z5614,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2531 49),(R Z6598 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3259 u119 119),(R (R Z7651 u64 64) u88 88),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z1141,(R (R Z5134 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1956,Z5813,Z1956,Z1956⟩,⟨Z2734,(R Z6840 u104 104),Z2734,Z2734⟩,⟨Z3491,Z7777,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3575,Z7825,(R u1 Z36 1)⟩,⟨Z1210,(R (R Z5160 u14 14) u78 78),Z1210,Z1210⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨Z2773,Z6894,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z285 72),Z3813,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1441,Z5299,Z1441,Z1441⟩,⟨(R u12 Z2252 12),(R Z6202 u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u106 Z2982 106),(R Z7207 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4187 u14 14) u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1580 93),Z5472,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),(R Z6500 u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3088,(R Z7516 u28 28),Z3088,Z3088⟩⟩,⟨⟨Z1002,(R (R Z5082 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1825,Z5674,Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z6648,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3308,(R Z7690 u28 28),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1304 u81 81),(R (R Z5189 u14 14) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u106 Z2166 106),(R Z6014 u119 119),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2792,(R Z6975 u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3854,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u29 Z1471 29),Z5318,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),(R Z6292 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3006,Z7285,Z3006,Z3006⟩⟩,⟨⟨(R u80 Z755 80),Z4356,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5528,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2491 49),Z6536,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3104,Z7534,Z3104,Z3104⟩⟩,⟨⟨Z1035,(R (R Z5100 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1847,Z5716,Z1847,Z1847⟩,⟨Z2652,(R Z6712 u64 64),Z2652,Z2652⟩,⟨Z3331,(R (R Z7719 u28 28) u119 119),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3691,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1346,Z5223,Z1346,Z1346⟩,⟨(R u106 Z2188 106),Z6062,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z2861 u64 64),Z7029,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1492 93),Z5376,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3034,(R Z7350 u28 28),Z3034,Z3034⟩⟩,⟨⟨Z906,Z4601,Z906,Z906⟩,⟨(R Z1734 u42 42),Z5580,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2516 113),(R Z6568 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3206,(R Z7566 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z1111,(R (R Z5118 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5782,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2674,(R (R Z6821 u88 88) u104 104),Z2674,Z2674⟩,⟨Z3390,(R (R Z7747 u64 64) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3760,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1383 u28 28),Z5257,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨(R u113 Z2939 113),(R Z7136 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4147 u14 14) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1528 93),Z5433,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),(R Z6466 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3055,(R Z7397 u64 64),Z3055,Z3055⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5061 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u103 Z1796 103),Z5621,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2551 113),(R Z6604 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3291,(R (R Z7660 u88 88) u104 104),Z3291,Z3291⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5138 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,Z5857,Z1969,Z1969⟩,⟨Z2748,(R Z6848 u104 104),Z2748,Z2748⟩,⟨Z3512,Z7789,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3536,(R (R Z7802 u64 64) u104 104),(R u1 Z13 1)⟩,⟨Z1164,(R (R Z5145 u14 14) u78 78),Z1164,Z1164⟩,⟨(R Z1976 u104 104),Z5867,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2754,(R Z6857 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u83 Z1391 83),Z5268,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2236,Z6146,Z2236,Z2236⟩,⟨Z2959,Z7153,Z2959,Z2959⟩⟩,⟨⟨Z555,(R (R Z4165 u14 14) u78 78),Z555,Z555⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R Z6476 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7505 u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u83 Z971 83),(R (R Z5068 u14 14) u78 78),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R u103 Z1808 103),Z5645,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2556 113),(R (R Z6614 u104 104) u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3296,(R Z7668 u88 88),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,Z7846,(R u1 Z42 1)⟩,⟨(R Z1224 u8 8),(R (R Z5178 u14 14) u78 78),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5990,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2778,(R Z6948 u28 28),Z2778,Z2778⟩⟩,⟨⟨Z314,Z3823,Z314,Z314⟩,⟨Z1450,Z5304,Z1450,Z1450⟩,⟨(R Z2263 u42 42),(R Z6232 u64 64),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2987,(R (R Z7240 u28 28) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4229,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1591 93),Z5495,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6510 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3093,Z7522,Z3093,Z3093⟩⟩,⟨⟨(R (R Z1014 u19 19) u28 28),(R (R Z5087 u14 14) u78 78),(R (R Z1014 u19 19) u28 28),(R (R Z1014 u19 19) u28 28)⟩,⟨Z1830,Z5696,Z1830,Z1830⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z6658 u119 119),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3314,(R Z7698 u28 28),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1328 u28 28),Z5198,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2176 106),Z6024,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2840,Z6994,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z346 103),Z3861,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1477 29),Z5338,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),Z6362,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3016,(R Z7312 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4491,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1654 u88 88),Z5547,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2501 49),Z6546,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7542 u104 104) u119 119),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z5740,Z1858,Z1858⟩,⟨Z2661,(R Z6767 u88 88),Z2661,Z2661⟩,⟨Z3351,(R (R Z7726 u28 28) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,⟨Z1353,Z5236,Z1353,Z1353⟩,⟨Z2209,(R Z6072 u104 104),Z2209,Z2209⟩,⟨(R (R Z2887 u104 104) u119 119),Z7086,(R (R Z2887 u104 104) u119 119),(R (R Z2887 u104 104) u119 119)⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨(R u93 Z1497 93),Z5385,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6396,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3042,(R Z7369 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z922,Z4616,Z922,Z922⟩,⟨(R u106 Z1752 106),Z5585,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2524 49),Z6578,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),(R (R Z7638 u28 28) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1121,(R (R Z5125 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1924,Z5787,Z1924,Z1924⟩,⟨Z2679,(R (R Z6831 u28 28) u104 104),Z2679,Z2679⟩,⟨Z3462,(R Z7758 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3548,(R (R Z7808 u104 104) u119 119),(R u65 Z23 65)⟩,⟨(R u83 Z1191 83),(R (R Z5151 u14 14) u78 78),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5871,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2763,Z6864,Z2763,Z2763⟩⟩,⟨⟨Z244,Z3793,Z244,Z244⟩,⟨(R u83 Z1400 83),Z5275,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2240,(R Z6156 u119 119),Z2240,Z2240⟩,⟨(R Z2970 u42 42),(R Z7176 u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4172 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1557 29),Z5460,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6484 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3080,(R Z7509 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R (R Z5072 u14 14) u78 78),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨Z2575,(R (R Z6626 u64 64) u104 104),Z2575,Z2575⟩,⟨Z3300,(R (R Z7677 u64 64) u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1255 29),(R (R Z5182 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6000 u104 104),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2782,Z6952,Z2782,Z2782⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3829,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1462 u76 76),Z5308,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2273,Z6254,Z2273,Z2273⟩,⟨(R u106 Z2991 106),Z7251,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4251,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),Z5502,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2471 80),(R (R Z6518 u28 28) u119 119),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3097,Z7526,Z3097,Z3097⟩⟩,⟨⟨(R u83 Z1019 83),(R (R Z5091 u14 14) u78 78),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1834,Z5701,Z1834,Z1834⟩,⟨Z2645,Z6680,Z2645,Z2645⟩,⟨Z3318,(R (R Z7706 u28 28) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1335,Z5210,Z1335,Z1335⟩,⟨(R u106 Z2180 106),Z6036,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2846,(R Z7010 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3874,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1485 93),Z5358,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R Z6370 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3026,(R (R Z7332 u28 28) u88 88),Z3026,Z3026⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4567,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5572,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6554 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3179 u64 64),Z7546,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5111 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u104 104),Z5747,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2667,(R Z6778 u64 64),Z2667,Z2667⟩,⟨Z3359,(R Z7733 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3726,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1357,Z5247,Z1357,Z1357⟩,⟨Z2213,Z6080,Z2213,Z2213⟩,⟨(R (R (R Z2891 u88 88) u104 104) u119 119),Z7092,(R (R (R Z2891 u88 88) u104 104) u119 119),(R (R (R Z2891 u88 88) u104 104) u119 119)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4131 u14 14) u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1501 29),Z5410,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R (R Z6452 u28 28) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3046,Z7377,Z3046,Z3046⟩⟩,⟨⟨Z926,Z4691,Z926,Z926⟩,⟨(R u106 Z1758 106),Z5603,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2528 49),(R Z6586 u119 119),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3243,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3243,Z3243⟩⟩,⟨⟨Z1138,(R (R Z5129 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1943,Z5809,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R (R Z6835 u28 28) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3467,(R Z7771 u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,Z7818,(R u65 Z28 65)⟩,⟨Z1205,(R (R Z5155 u14 14) u78 78),Z1205,Z1205⟩,⟨(R (R u103 Z2029 103) u119 119),Z5958,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨Z2770,Z6876,Z2770,Z2770⟩⟩,⟨⟨(R Z270 u8 8),Z3800,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u83 Z1406 83),Z5282,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u12 Z2249 12),(R Z6186 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2976,(R Z7204 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4180 u14 14) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1567 29),Z5469,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R Z6494 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3085,(R Z7513 u28 28),Z3085,Z3085⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R (R Z5077 u14 14) u78 78),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1822,Z5669,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6634,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3304,(R (R (R Z7684 u64 64) u88 88) u119 119),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6008,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2786,(R (R Z6971 u28 28) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z332 72),Z3847,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1468 29),Z5312,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2280 106),Z6274,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3000,(R (R Z7271 u64 64) u104 104),Z3000,Z3000⟩⟩,⟨⟨(R Z747 u16 16),Z4291,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5516,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2480 80),(R (R Z6530 u28 28) u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3101,(R Z7531 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z1029,(R (R Z5097 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1838,Z5708,Z1838,Z1838⟩,⟨Z2649,(R Z6690 u119 119),Z2649,Z2649⟩,⟨Z3326,(R Z7712 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3677,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1343,Z5217,Z1343,Z1343⟩,⟨(R u106 Z2185 106),(R Z6054 u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2853,Z7017,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z420 1),Z3878,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1489 93),Z5369,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6378,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3031,(R (R Z7345 u28 28) u104 104),Z3031,Z3031⟩⟩,⟨⟨Z894,Z4580,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5577,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6562,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3195,Z7559,Z3195,Z3195⟩⟩,⟨⟨Z1096,(R (R Z5115 u14 14) u78 78),Z1096,Z1096⟩,⟨(R Z1870 u104 104),Z5759,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2671,(R Z6805 u64 64),Z2671,Z2671⟩,⟨Z3384,(R Z7741 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3756,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1376,Z5254,Z1376,Z1376⟩,⟨Z2220,(R Z6088 u119 119),Z2220,Z2220⟩,⟨(R u113 Z2921 113),(R Z7111 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4137 u14 14) u78 78),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1507 29),Z5426,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R Z6460 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3050,Z7390,Z3050,Z3050⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z5058 u14 14) u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1787 u39 39),Z5615,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2532 49),(R Z6599 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3260,(R (R Z7652 u88 88) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z5135 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1957,Z5814,Z1957,Z1957⟩,⟨Z2737,Z6841,Z2737,Z2737⟩,⟨Z3495,(R Z7778 u119 119),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3578,(R Z7833 u119 119),(R u1 Z37 1)⟩,⟨Z1212,(R (R Z5161 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2047,(R Z5982 u88 88),Z2047,Z2047⟩,⟨Z2774,(R Z6900 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z286 72),Z3816,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1443,Z5300,Z1443,Z1443⟩,⟨Z2259,Z6210,Z2259,Z2259⟩,⟨Z2983,Z7209,Z2983,Z2983⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4188 u14 14) u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1581 93),Z5476,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R (R Z6502 u28 28) u104 104),Z2435,Z2435⟩,⟨Z3089,(R Z7517 u28 28),Z3089,Z3089⟩⟩,⟨⟨Z1005,(R (R Z5083 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1826,Z5676,Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R Z6651 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3309,(R Z7691 u28 28),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R (R Z5190 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u106 Z2170 106),(R Z6016 u119 119),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2796,(R (R Z6981 u64 64) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3855,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1472 29),Z5321,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),(R Z6354 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3007,(R Z7308 u88 88),Z3007,Z3007⟩⟩,⟨⟨(R u80 Z756 80),Z4364,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1642 80),Z5529,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2492 49),(R Z6538 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7538 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z5101 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1848,Z5719,Z1848,Z1848⟩,⟨Z2653,(R Z6752 u88 88),Z2653,Z2653⟩,⟨Z3333,(R (R Z7722 u28 28) u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3694,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,Z5225,Z1347,Z1347⟩,⟨Z2189,Z6064,Z2189,Z2189⟩,⟨(R Z2862 u64 64),Z7054,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),Z5378,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6386 u119 119),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3035,(R (R Z7352 u28 28) u64 64),Z3035,Z3035⟩⟩,⟨⟨Z907,Z4607,Z907,Z907⟩,⟨Z1735,Z5581,Z1735,Z1735⟩,⟨(R u113 Z2518 113),(R Z6570 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3207,(R (R Z7634 u28 28) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z1114,(R (R Z5121 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z5783,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2675,(R Z6822 u88 88),Z2675,Z2675⟩,⟨Z3432,Z7748,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z194,Z3761,Z194,Z194⟩,⟨(R (R Z1384 u19 19) u28 28),Z5258,(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨Z2230,Z6096,Z2230,Z2230⟩,⟨Z2942,(R Z7144 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z531,(R (R Z4151 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1530 93),Z5434,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,(R Z6468 u88 88),Z2382,Z2382⟩,⟨Z3060,(R (R Z7501 u28 28) u88 88),Z3060,Z3060⟩⟩,⟨⟨(R u83 Z967 83),(R (R Z5062 u14 14) u78 78),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u103 Z1797 103),Z5622,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2552 113),(R Z6606 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3292,(R (R Z7661 u88 88) u104 104),Z3292,Z3292⟩⟩,⟨⟨Z1146,(R (R Z5139 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z1971 u104 104),Z5860,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2749,Z6849,Z2749,Z2749⟩,⟨Z3527,(R Z7790 u64 64),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35765 ok35765)
