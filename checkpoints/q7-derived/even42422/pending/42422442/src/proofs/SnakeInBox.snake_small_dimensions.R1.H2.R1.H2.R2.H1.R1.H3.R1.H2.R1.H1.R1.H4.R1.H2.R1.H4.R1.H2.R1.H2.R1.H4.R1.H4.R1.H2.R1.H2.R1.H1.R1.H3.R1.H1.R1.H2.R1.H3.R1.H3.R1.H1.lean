import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s41568 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375445) (lf 127556637229126) (lf 548869)) (node (lf 1026915284114751620) (lf 13087801408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 9371954881531346681884) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 963886874261880886) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033287691) (lf 3539327) (lf 8781623047872106397734) (lf 5033287691)) (node (lf 1433647) (lf 1144030864524427348) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 117658348077086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 9371954907919625748556) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15944596496403) (lf 1144000075715338268) (lf 8781695132953935151192) (lf 15944596496403)) (node (lf 134702322458773) (lf 7527082313574408159256) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 131952938975276) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 8560181037701221892104) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945329673) (lf 107214061092910) (lf 48929945329673) (lf 48929945329673)) (node (lf 864795044384964764) (lf 7084324429206577840156) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827019) (lf 918833285130797108) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 101165136543766) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3318163) (lf 129757942218856) (lf 1335435)) (node (lf 2617548809) (lf 963880277192015939) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874249) (lf 7084333437505344225310) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 112163071557696) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472331) (lf 864774695634100248) (lf 118759604551736) (lf 13758472331)) (node (lf 1071952929991475342) (lf 6641530511643681980440) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16174948557) (lf 7527055302971760164908) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 9372026969911710318676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 918821190502998046) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 105563317338136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 7896017207143898185774) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 90169349013516) (lf 17114783975) (lf 17114783975))) (node (node (lf 119309428007049) (lf 918833290969448500) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325167) (lf 9371729701549977747484) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 7896107282434980642868) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 7969741119849947774998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3260781) (lf 8560118002699601379364) (lf 13221601413)) (node (lf 860169) (lf 963882476215304259) (lf 860169) (lf 860169)) (node (lf 8560262142083443769540) (lf 8264952079822667284510) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145189) (lf 8855401031261475225664) (lf 16175145189) (lf 16175145189))) (node (node (lf 25840603750411) (lf 1008913529116033048) (lf 8560262135479863541828) (lf 25840603750411)) (node (lf 92487031301390908245950482) (lf 7526983234382605828120) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 9371756731943835041836) (lf 1744981) (lf 1744981)) (node (lf 7584194641) (lf 108860778528776) (lf 7584194641) (lf 7584194641))) (node (node (lf 7822230220957885309060) (lf 1144001175226966046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 9371864807339775852568) (lf 12953526453) (lf 12953526453)) (node (lf 48933972287513) (lf 7896071250339426730030) (lf 48933972287513) (lf 48933972287513)) (node (lf 135256306680024) (lf 8781325797102559870990) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 990895282651824268) (lf 1144013272338382900) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1614019) (lf 1144000075715231772) (lf 1614019) (lf 1614019)) (node (lf 123709890961617) (lf 9371900851529957670964) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424565) (lf 91270471270436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3342711) (lf 129753378816036) (lf 13355901063)) (node (lf 59926403964965) (lf 15033172035) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 7896071241543333707806) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 9371900862525073948744) (lf 7315742797) (lf 7315742797))) (node (node (lf 9530605704) (lf 107212853133340) (lf 8707908146763358076998) (lf 9530605704)) (node (lf 93091568025198314593337364) (lf 8855211858086892765208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 8855301941074556616748) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662515) (lf 8560036922513145774088) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532435) (lf 11543273516) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 6346391615862070296604) (lf 4362575925) (lf 4362575925)) (node (lf 14564368585) (lf 116559910174766) (lf 14564368585) (lf 14564368585)) (node (lf 140204243271870) (lf 6124994653782087483412) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 417827) (lf 117660831105078) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 7896125283639350624284) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 13422362678) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 107764488110136) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 135253218738246) (lf 548883)) (node (lf 3691372583) (lf 963875879145463872) (lf 3691372583) (lf 3691372583)) (node (lf 44535120453641) (lf 774706000950558750) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 1008923970718318646) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 878287699444989976) (lf 130853024677926) (lf 13624270987)) (node (lf 3154436111) (lf 1080981569252753494) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 7896161313535881281566) (lf 1712209) (lf 1712209)) (node (lf 1080994218401956012) (lf 131955623329876) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 29139004497941) (lf 783713199668355102) (lf 130856380121176) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 8855247886883911794712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 9371900847131911159852) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 7969930263337716285448) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 1080959579020197934) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592287) (lf 7895981168451274506268) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 1144013269854765108) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 129752439291926) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 134156257230956) (lf 7158066364012550996100)) (node (lf 860199) (lf 1080973874818842696) (lf 860199) (lf 860199)) (node (lf 128106595147973) (lf 7822203200455068467230) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 8855355995265201438784) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537246853) (lf 918823944382414872) (lf 129754720993336) (lf 10537246853)) (node (lf 4362461229) (lf 85772107743256) (lf 4362461229) (lf 4362461229)) (node (lf 16175079633) (lf 8264925065921484406828) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017710) (lf 9372026976508780085344) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516071190661) (lf 954849988058570782) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 8855301930079440338968) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 900815587817996334) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323415) (lf 127552744914956) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7969822186296669536392) (lf 13087703092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047702584) (lf 98966515908636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587351) (lf 7896125296833490157620) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 8560117995003019984918) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 8560172045895129923620) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 1080976071694614604) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769480) (lf 900806791724974110) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110461640) (lf 9372026958916594040896) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671480971) (lf 1144003925751349272) (lf 8707908145663846449220) (lf 10671480971)) (node (lf 1089970077883973778) (lf 8264852997332330070040) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 64327135043605) (lf 11543167020) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 130851011411976) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30238650343447) (lf 810742501865848876) (lf 30238650343447) (lf 30238650343447)) (node (lf 516157) (lf 131951596797976) (lf 516157) (lf 516157)) (node (lf 119311441764553) (lf 7527172397661583638574) (lf 119311441764553) (lf 119311441764553)) (node (lf 135255501242552) (lf 118756785979406) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1288081174635470870) (lf 107215269134390) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1613893) (lf 7822284264148849655836) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 8855446060660679245876) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408183) (lf 127554355527716) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1677795335) (lf 3375485) (lf 7231952430489609371686) (lf 1677795335)) (node (lf 7315234829) (lf 16107724912) (lf 7315234829) (lf 7315234829)) (node (lf 12249124497688531386436) (lf 7527172388865490616350) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194605) (lf 116561923440716) (lf 7584194605) (lf 7584194605))) (node (node (lf 13959807112) (lf 10940022812) (lf 129755660517446) (lf 13959807112)) (node (lf 99517816152213) (lf 7084333434206809341976) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 7822320301741961707564) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1108019665060905138) (lf 7969822176946659196936) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 963857191877664914) (lf 954857684640227372) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094074925) (lf 7084261378811794538524) (lf 4094074925) (lf 4094074925)) (node (lf 123709622395033) (lf 139649654702126) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162371) (lf 107762072190996) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 131954482479158) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 116558702215196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 1144024264971190326) (lf 1892547) (lf 1892547)) (node (lf 3227973) (lf 135252279214136) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 129756331606096) (lf 1204357)) (node (lf 127005338427527) (lf 1144019866924638272) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852101) (lf 94568603549726) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 1144037459110920246) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888523) (lf 774702703288090648) (lf 107764488110136) (lf 24740957888523)) (node (lf 61026049810447) (lf 1144031961552699459) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192777) (lf 8265105202209998159902) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574767) (lf 139652339056726) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46731190509573) (lf 89620801306654) (lf 130857722298476) (lf 46731190509573)) (node (lf 65424767508531) (lf 10200989720) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441748119) (lf 8855446056262632734764) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975162455) (lf 8707836055084459556872) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 101715094462613) (lf 107214463746100) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341879) (lf 7084333436405832597532) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 7822284277342989189172) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 7305649325995941199894) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 1998964) (lf 4630683653)) (node (lf 466981) (lf 13690830883) (lf 466981) (lf 466981)) (node (lf 128106595147913) (lf 9371729702649489375262) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 123158187999296) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758603405) (lf 10201096216) (lf 7969885260326791331908) (lf 13758603405)) (node (lf 7583834159) (lf 8855139800492854706200) (lf 7583834159) (lf 7583834159)) (node (lf 102158438002440724053245970) (lf 7084360466799689891884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144045712696983726) (lf 6124994647185017716744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670533) (lf 963857187447529502) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 7822320290746845429784) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 963865983540707374) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896633) (lf 7969741114352389636108) (lf 16577896633) (lf 16577896633))) (node (node (lf 1279055281468375052) (lf 963869282075697204) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953567420) (lf 8855247889082935050268) (lf 12953567420) (lf 12953567420)) (node (lf 1843297) (lf 116560312827956) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 7674737329858134196246) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9002902910864219226148) (lf 9597689991)) (node (lf 11611234443) (lf 1144026463994478659) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 963857187447685150) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 8855355999663247949896) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745353871) (lf 734173611149213724) (lf 130855037943876) (lf 11745353871)) (node (lf 64324987412517) (lf 774702702415675416) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308434414017740820) (lf 1080958476085542956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919587536) (lf 6789140484234552836104) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 30238650327047) (lf 107213926875180) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564861) (lf 8855392002071987912728) (lf 1564861) (lf 1564861)) (node (lf 15101272279) (lf 8855337970971087274030) (lf 15101272279) (lf 15101272279)) (node (lf 25502253116) (lf 90169483231246) (lf 25502253116) (lf 25502253116))) (node (node (lf 122056462221454) (lf 112155286855734) (lf 122056462221454) (lf 122056462221454)) (node (lf 97926681115943859833552900) (lf 9371810766343270563868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 918839882200645686) (lf 843843) (lf 843843)) (node (lf 3391803) (lf 101166210285606) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110511187370119) (lf 3473789) (lf 7969876236634862157862) (lf 110511187370119)) (node (lf 130304812884133) (lf 963886879429279828) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 8855337962174994251806) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 139651667968076) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422740499) (lf 954870333855924252) (lf 8707908152260916215888) (lf 3422740499)) (node (lf 103916265447573) (lf 7822203197156533583896) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 112161729380396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564565) (lf 7305793433487435923464) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 1008913530458210348) (lf 1253401) (lf 1253401)) (node (lf 499757) (lf 7822131141761518780444) (lf 499757) (lf 499757)) (node (lf 778323) (lf 9371900848231422787630) (lf 778323) (lf 778323)) (node (lf 3227907) (lf 127553281785876) (lf 3227907) (lf 3227907))) (node (node (lf 55528894275589) (lf 900825483422752832) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035945575462789314) (lf 139648446742556) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 1008918473160097846) (lf 1925283) (lf 1925283)) (node (lf 3244363) (lf 118760409858116) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 129756868477016) (lf 1204359)) (node (lf 126455045701766) (lf 13422362691) (lf 126455045701766) (lf 126455045701766)) (node (lf 48933166948361) (lf 8855211861385427648542) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 7822320312737077985344) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 878300893584719896) (lf 9002947957855609290808) (lf 42334217805837)) (node (lf 105015105872015) (lf 1144046255204073539) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 9371954882630858309662) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 8265105231896812109908) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190675) (lf 900806791724818462) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258007) (lf 1080947480969265176) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 7084360467899201519662) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386390102) (lf 127552476479496) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 119309428007063) (lf 878307492533633076) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575599) (lf 7822203199355556839452) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 9371810779537410097204) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 90170020102166) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3424615) (lf 8560036937906308562980) (lf 11074084997)) (node (lf 7046897701) (lf 954875282128011340) (lf 7046897701) (lf 7046897701)) (node (lf 128106595131529) (lf 7527082316872943042590) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 8265096213702441074752) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552835717) (lf 963853888912646168) (lf 7969930296323065118788) (lf 112711552835717)) (node (lf 925761) (lf 6641539518842936737816) (lf 925761) (lf 925761)) (node (lf 16309215443) (lf 7822230229749414133804) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 90169080578056) (lf 7584211049) (lf 7584211049))) (node (node (lf 7822122132367603810436) (lf 1008895937332641822) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 112160387203096) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 7379562416274619760686) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443580633) (lf 8707836057283482812428) (lf 16443580633) (lf 16443580633))) (node (node (lf 103364630315148) (lf 1008913530995081268) (lf 103364630315148) (lf 103364630315148)) (node (lf 565315) (lf 10469425180) (lf 565315) (lf 565315)) (node (lf 193520556818520) (lf 139650057355316) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457325) (lf 9076770944255903072278) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3162487) (lf 8707836070477622345764) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 14227767363) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 7379562407478526738462) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 131954818023496) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722761) (lf 878296495806578716) (lf 114362497499206) (lf 9597722761)) (node (lf 64325255864341) (lf 94568200896536) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 105564659515436) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 90169080578056) (lf 1990771) (lf 1990771))) (node (node (lf 118207768879251) (lf 878307491996762156) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564843) (lf 9371909843336049639448) (lf 1564843) (lf 1564843)) (node (lf 14564384921) (lf 7896125293534955274286) (lf 14564384921) (lf 14564384921)) (node (lf 1720444884563509310) (lf 127552879132686) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1335331) (lf 116559171977270) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 7896107269240841109532) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 1008911876090232886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 129753513033766) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490135177) (lf 3383707) (lf 7969930279830390702118) (lf 13490135177)) (node (lf 1062944631225090188) (lf 1008922877850550356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 8265060166213724373022) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 8265105227498765598796) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 129756331606096) (lf 12013723795)) (node (lf 134702591025301) (lf 9371729699350954491928) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 9371864818334892130348) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662549) (lf 8707745983091911983112) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301641) (lf 1144008871808360492) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 9371657643955939688476) (lf 12953559197) (lf 12953559197)) (node (lf 1827037) (lf 8855446057362144362542) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 1212436) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565637) (lf 918841539252813888) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 9371900838335818137628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 14362001462) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 134153572876356) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548871) (lf 3391829) (lf 129755660517446) (lf 548871)) (node (lf 1026919682161262724) (lf 954868679756480547) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 9372026939125384740892) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 1008922871206674486) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 10939293750) (lf 9076770953051996094502) (lf 9597722763)) (node (lf 3154468903) (lf 1144030862041055299) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132620) (lf 123155906297886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218402152652) (lf 9372026965513663807564) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 29139004465171) (lf 1144021518205829148) (lf 127557845188696) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 98966247473176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 139649520484396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443416757) (lf 8707754990291166740488) (lf 16443416757) (lf 16443416757))) (node (node (lf 48932092846101) (lf 864786796906020910) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564735) (lf 7379472334386467536924) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 12080037940) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 107762206408726) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3375457) (lf 130857453863016) (lf 1597579)) (node (lf 7046750245) (lf 963880284506996808) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745161) (lf 7379481342685233922078) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 7822338327135587500096) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 864774695835664408) (lf 127555697705016) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 702645108377616408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353737) (lf 95669054717996) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485231) (lf 8855446079352376918102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321931657349) (lf 10940039198) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104703966975552176150) (lf 7822284261949826400280) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 8264952088618760306734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 107761535320076) (lf 17114783959) (lf 17114783959))) (node (node (lf 828746454143238280) (lf 918841538447507508) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325151) (lf 810733698457960476) (lf 17114325151) (lf 17114325151)) (node (lf 15101321431) (lf 8855337974269622157364) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 8781397859094644441110) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 101166076067876) (lf 11074183301)) (node (lf 7046897673) (lf 963882483530252364) (lf 7046897673) (lf 7046897673)) (node (lf 7969930299079227113608) (lf 8855247890182446678046) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 9371909865326282195008) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750407) (lf 1080953530968047640) (lf 8707836088069808390212) (lf 25840603750407)) (node (lf 12148170899) (lf 86871619387416) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 864785690750533676) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584161873) (lf 114358336749576) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 1144021518340046878) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 116558433779736) (lf 12416622745) (lf 12416622745)) (node (lf 53332287234073) (lf 8265006131814288850990) (lf 53332287234073) (lf 53332287234073)) (node (lf 135256306679992) (lf 101164599672846) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1302559) (lf 1144013269854871604) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 7379562406379015110684) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 8265105214304626065460) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506485) (lf 101166076067876) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 130852890460196) (lf 13356032135)) (node (lf 59926403964941) (lf 15033983072) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 8265006123018195828766) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 8855401035659521736776) (lf 7315742765) (lf 7315742765))) (node (node (lf 114358739894408) (lf 900827138327379996) (lf 8781695123058330501190) (lf 114358739894408)) (node (lf 93091568025198314593222676) (lf 9371720692151699734552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206597) (lf 9371810775139363586092) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 9002758780282980319240) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 13087637548) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 6420178592157042720796) (lf 4362575917) (lf 4362575917)) (node (lf 119311307448473) (lf 117659421818926) (lf 119311307448473) (lf 119311307448473)) (node (lf 140204243140798) (lf 7969669061156398088212) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1351843) (lf 123156241842230) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 8265060165114212745244) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 954873077803057206) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 108863999754296) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 1622086) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 1080969471201902627) (lf 6912598055) (lf 6912598055)) (node (lf 57730333745223) (lf 7084324430306089467934) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 1080981565829988406) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 711652308504789016) (lf 134151559610406) (lf 13624500363)) (node (lf 7449468967) (lf 1080981565829988419) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 8265096195010743402526) (lf 53331750395977) (lf 53331750395977)) (node (lf 1067481769849749676) (lf 139652204838996) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190542357) (lf 878297595452440606) (lf 8781713156148537688168) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 864774695634255896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 8265105209906579554348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975260759) (lf 8560226073697495678984) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10330573028832560988168) (lf 1144009973803499566) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523358271) (lf 8855211860285916020764) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 7379562419573154644020) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 135249997512726) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3514795) (lf 135255768875116) (lf 872488965)) (node (lf 3825524745) (lf 1144024267454660680) (lf 3825524745) (lf 3825524745)) (node (lf 110514274869385) (lf 7895990176750040891422) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 9371864829330008408128) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988677) (lf 918817891968114712) (lf 134152767569976) (lf 11610988677)) (node (lf 7583686701) (lf 7822122132363240767512) (lf 7583686701) (lf 7583686701)) (node (lf 1080987069898653896) (lf 8855220876281263800364) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1080995317913796782) (lf 76974940848136) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235077) (lf 954852741804097566) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558581) (lf 9371810764144247308312) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 918829986595913774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050111280365782) (lf 129751768203276) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 972878684850667656) (lf 954862082686738484) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115624304824) (lf 7822230220953321111580) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967038111) (lf 8265060178308352278580) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 101165136543766) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3309935) (lf 107763145932836) (lf 1543626759)) (node (lf 7181033515) (lf 1080976068271767619) (lf 7181033515) (lf 7181033515)) (node (lf 8560262142083443753096) (lf 918821190502891550) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 112163608428616) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 1143997876692082712) (lf 127556503011396) (lf 11745222795)) (node (lf 1482805) (lf 8855148807692109463576) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623812) (lf 954857684640120876) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507057856721) (lf 134149546344456) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47830836387863) (lf 810742495423397932) (lf 47830836387863) (lf 47830836387863)) (node (lf 499763) (lf 139648178307096) (lf 499763) (lf 499763)) (node (lf 14564384981) (lf 109962840309806) (lf 14564384981) (lf 14564384981)) (node (lf 134155989614776) (lf 127552879132686) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1288081174635470862) (lf 109955995164726) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 46734412161093) (lf 7896071240443822080028) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958062288) (lf 9371954894725486215220) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424567) (lf 129753378816036) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899151881) (lf 3391869) (lf 7969822193439333613606) (lf 4899151881)) (node (lf 59926403915789) (lf 17046986878) (lf 59926403915789) (lf 59926403915789)) (node (lf 12248998395249496195084) (lf 109961766567966) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129722466349) (lf 117661435084876) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13959790728) (lf 10469531676) (lf 130855172161606) (lf 13959790728)) (node (lf 134702322573477) (lf 7379481339386699038744) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 7896107278036934131756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 8560117987306438590472) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 963864889196724268) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074909) (lf 7379409283991684235292) (lf 4094074909) (lf 4094074909)) (node (lf 15101272217) (lf 7896161322331974303790) (lf 15101272217) (lf 15101272217)) (node (lf 3187075) (lf 108861583835156) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 139648916504630) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 117658213859356) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 13690830902) (lf 1892515) (lf 1892515)) (node (lf 3260741) (lf 1507384) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 130855843250256) (lf 1335429)) (node (lf 95668720124038) (lf 1144021520621748288) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729796874309) (lf 7822194193255813709854) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 1144046255204073526) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932939) (lf 878296495538143256) (lf 9002902921859335503928) (lf 42333143932939)) (node (lf 61026049777679) (lf 1080987066810892384) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271052884082760) (lf 8855401012569777553438) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826438324271) (lf 131956428636256) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801187861) (lf 86865915330590) (lf 134156257230956) (lf 46732801187861)) (node (lf 31339772698647) (lf 954846689523843096) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 9371954890327439704108) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975162423) (lf 118756383326216) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 119307280507029) (lf 864790088797028387) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 7379481341585722294300) (lf 4228243487) (lf 4228243487)) (node (lf 1008927826794610844) (lf 7896071253637961613364) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326231) (lf 7969732112650693017622) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 2015350) (lf 4630814725)) (node (lf 303113) (lf 13691543628) (lf 303113) (lf 303113)) (node (lf 128107132035269) (lf 810734797969588254) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 131954281152576) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758734477) (lf 13087473688) (lf 8560181070686570725444) (lf 13758734477)) (node (lf 532525) (lf 9371648634557661675544) (lf 532525) (lf 532525)) (node (lf 14430150867) (lf 7379508371979579588652) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 6789077433839769534472) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 963859941058854942) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558553) (lf 7896107267041817853976) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603593) (lf 1008901980485500974) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577798361) (lf 9002839847275296391180) (lf 16577798361) (lf 16577798361))) (node (node (lf 156134677913620) (lf 963877534721294388) (lf 156134677913620) (lf 156134677913620)) (node (lf 12953567416) (lf 9371756723147742019612) (lf 12953567416) (lf 12953567416)) (node (lf 53332690018385) (lf 117659824472116) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 8560181045397803286550) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3228021) (lf 9076689887159191650340) (lf 10134560903)) (node (lf 15772000427) (lf 1144026468625399884) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 1008893184392478750) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 116561655005256) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 711654507528044572) (lf 7969930297422576746566) (lf 96217938911371)) (node (lf 64324987412501) (lf 7084324427007554584600) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308436063486509076) (lf 1144008871808253996) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507124990160) (lf 7969732104954111623176) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 47832447049751) (lf 864785690750451747) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 9371900836136794882072) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 9371846805035894243374) (lf 123709622509721) (lf 123709622509721)) (node (lf 208914994790460) (lf 7969741115451901263886) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 122058542669974) (lf 442403) (lf 122058542669974) (lf 122058542669974)) (node (lf 117111747322053) (lf 7527172387765978988572) (lf 117111747322053) (lf 117111747322053)) (node (lf 876611) (lf 12885426230) (lf 876611) (lf 876611)) (node (lf 3440955) (lf 107763280150566) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10268778629) (lf 3506557) (lf 8560172046994641551398) (lf 10268778629)) (node (lf 130303739076749) (lf 963886874261880899) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 9371846796239801221150) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 7896161338824648720460) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 963856087936163868) (lf 8781695128555888640080) (lf 10134659219)) (node (lf 134702859493557) (lf 7895990173451506008088) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834291348) (lf 7822338316140471222316) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852564533) (lf 7674728314962298044424) (lf 7852564533) (lf 7852564533))) (node (node (lf 13745439023113) (lf 1080958479508570156) (lf 13745439023113) (lf 13745439023113)) (node (lf 499741) (lf 7895918118056491204636) (lf 499741) (lf 499741)) (node (lf 778315) (lf 8265105211006091182126) (lf 778315) (lf 778315)) (node (lf 3260675) (lf 129752305074196) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044026257412) (lf 900827140743299136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963880284776317062) (lf 7896161312436369653788) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 1080976068271767606) (lf 1990851) (lf 1990851)) (node (lf 3293515) (lf 127556503011396) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 130856380121176) (lf 1335431)) (node (lf 1035923583015338118) (lf 13423370312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 9371720695450234617886) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 7896107289032050409536) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797121270128132100) (lf 89620398653464) (lf 114361557975096) (lf 9887797121270128132100)) (node (lf 131403384938639) (lf 5829873772398985314328) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 9372026940224896368670) (lf 14027432137) (lf 14027432137)) (node (lf 132507192090799) (lf 8855401042256591503444) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108257235091) (lf 900806791725080606) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 1143997876691976216) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 7379508373079091216430) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798700558169410289718) (lf 129751499767816) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101715094446217) (lf 900818892459933748) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 7895990175650529263644) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 7527172400960118521908) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 6789149499130388987926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 9002758795676143108132) (lf 13221568645)) (node (lf 7046733833) (lf 954875276826345539) (lf 7046733833) (lf 7046733833)) (node (lf 128107668971721) (lf 98966650126366) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145191) (lf 8855392024062220468288) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552966797) (lf 963853888912908312) (lf 8560226106682844512324) (lf 112711552966797)) (node (lf 1466419) (lf 711652307632373784) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 7896017206044386557996) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 91268592222216) (lf 7584211025) (lf 7584211025))) (node (node (lf 7822230220957885309074) (lf 1080953531370700830) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 7822338305145354944536) (lf 3825639449) (lf 3825639449)) (node (lf 48934106505241) (lf 7527136368864564609070) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443580601) (lf 127552744914956) (lf 16443580601) (lf 16443580601))) (node (node (lf 120956816359564) (lf 1080962877555081268) (lf 120956816359564) (lf 120956816359564)) (node (lf 581699) (lf 954848888547098652) (lf 581699) (lf 581699)) (node (lf 193520556818512) (lf 7896161325630509187124) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195187) (lf 118757322850326) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3211639) (lf 9076770951952484466724) (lf 11208351879)) (node (lf 1417261) (lf 14228676692) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 7527136360068471586846) (lf 59928820162635) (lf 59928820162635)) (node (lf 1071986469458493610) (lf 139651399532616) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026924173) (lf 810737553593761820) (lf 8560262136579375169606) (lf 14026924173)) (node (lf 64324987297813) (lf 7822194189957278826520) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 7822284272944942678060) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 6789149491433807593480) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 900827139401121836) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 8855446045267516456984) (lf 1466539) (lf 1466539)) (node (lf 123709622493385) (lf 8265060175009817395246) (lf 123709622493385) (lf 123709622493385)) (node (lf 1720444884026638398) (lf 130851414065166) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 303139) (lf 116553870237750) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 8855337961075482624028) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1080969471201902646) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 130853024677926) (lf 3375425) (lf 3375425)))) (node (node (node (lf 900803497552822404) (lf 3408255) (lf 114360350015526) (lf 900803497552822404)) (node (lf 1062952877763674252) (lf 1080980469741125716) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 8855355976573503766558) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 8855401037858544992332) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 130855843250256) (lf 14161207443)) (node (lf 103915996881045) (lf 810731499434704920) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 116559775957036) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 107761266884616) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945346057) (lf 810743601377476654) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 6420241642551826022428) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 9371954891426951331886) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 6125057704176870785044) (lf 3449251) (lf 3449251))) (node (node (lf 125906229436549) (lf 12885426211) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 8265105201110486532124) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 15033172022) (lf 7852630117) (lf 7852630117)) (node (lf 3211601) (lf 1605700) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548875) (lf 3424597) (lf 130855172161606) (lf 548875)) (node (lf 8412526040113556504708) (lf 954868679756505152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 6420241643651337650206) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241477) (lf 1080980466318344246) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 734172511369134104) (lf 118758396592166) (lf 13624254603)) (node (lf 3154468879) (lf 1144030866671910996) (lf 3154468879) (lf 3154468879)) (node (lf 8707854107422429315212) (lf 131951999451166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152620) (lf 117661971955796) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46731190509587) (lf 774708756708950046) (lf 8781713147352444665944) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 7896017195049270280216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 7896161321232462676012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134705544077493) (lf 9002902895471056437256) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48932092846089) (lf 13087653934) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592311) (lf 94568469331996) (lf 4362592311) (lf 4362592311)) (node (lf 122060556353738) (lf 1008905279020384308) (lf 122060556353738) (lf 122060556353738)) (node (lf 3162383) (lf 108861718052886) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3408225) (lf 134155988795496) (lf 1335443)) (node (lf 466983) (lf 1008916280780783688) (lf 466983) (lf 466983)) (node (lf 99135164195684672269221896) (lf 7527055295275178770462) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 7896125303430559924288) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093899) (lf 900803493190197272) (lf 8781713129760258621496) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 7084252369413516525592) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206729) (lf 7822203208151649861676) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452463) (lf 9371954913417183887446) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339658901) (lf 10603749406) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407757334) (lf 7896071238244798824472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 9371756733043346669614) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 108861046964236) (lf 16577781975) (lf 16577781975))) (node (node (lf 972861642219094152) (lf 12080930868) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1144019871287591070) (lf 7084360458003596869660) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17114603743) (lf 9371846808334429126708) (lf 17114603743) (lf 17114603743)) (node (lf 3359007) (lf 91269531746326) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 7305793448880598712356) (lf 13221666949)) (node (lf 10920940896786177097736) (lf 1008918477656555596) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 8560226109437932765320) (lf 9371756724247253647390) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 8855446067257749012544) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961448981879698046982) (lf 1080947480969371672) (lf 8781623064364780814404) (lf 9961448981879698046982)) (node (lf 16308936883) (lf 7822131139562495524888) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 900814488306368556) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 118756383326216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 17044108140563) (lf 783720904101576748) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526425) (lf 117657945423896) (lf 12953526425) (lf 12953526425)) (node (lf 12691792317210438565960) (lf 8855301942174068244526) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 135256306548920) (lf 107761669537806) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1288063580368977934) (lf 1144021519816441908) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1663171) (lf 7527136358968959959068) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 8855401024664405458996) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522869) (lf 114360215797796) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 134151425392676) (lf 7305658333200028598407)) (node (lf 3020201997) (lf 16107462768) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 8855301933377975222302) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194661) (lf 8855446071655795523656) (lf 7584194661) (lf 7584194661))) (node (node (lf 114358739894408) (lf 918820090991370268) (lf 127556637229126) (lf 114358739894408)) (node (lf 101716973740197) (lf 6641611576436974796824) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 7527172396562072010796) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 91268592222216) (lf 16577880243) (lf 16577880243))) (node (node (lf 711652314142883974) (lf 954857684640038947) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362575901) (lf 6641539521041959993372) (lf 4362575901) (lf 4362575901)) (node (lf 14564368537) (lf 123156980039726) (lf 14564368537) (lf 14564368537)) (node (lf 140203706269886) (lf 90169885884436) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1368227) (lf 123158389325878) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 8855355975473992138780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 963880277192015926) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 118759604551736) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 118761215164496) (lf 1106053)) (node (lf 56628540203047) (lf 1080969474624847936) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 7379472335485979164702) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 1144031961552699446) (lf 15906676901) (lf 15906676901))) (node (node (lf 909820592747806859) (lf 878288798956634136) (lf 7969876246530466807864) (lf 909820592747806859)) (node (lf 7449468943) (lf 1080981571400237142) (lf 7449468943) (lf 7449468943)) (node (lf 62127843418185) (lf 8855392005370522796062) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994217999302828) (lf 123159664394326) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46732801155093) (lf 810737553727979550) (lf 129757942218856) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 900803493190090776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 8855401020266358947884) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260727) (lf 114358336749576) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10330573028832560971784) (lf 1144021519413788718) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228309039) (lf 9371720694350722990108) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 7527136372163099492404) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 1228822) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1933420) (lf 1409392645)) (node (lf 7046897703) (lf 1144024264971190339) (lf 7046897703) (lf 7046897703)) (node (lf 128107132035271) (lf 8264925058224903012382) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 116561118134336) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472325) (lf 918841536568459288) (lf 135252279214136) (lf 13758472325)) (node (lf 532527) (lf 7895909108658213191704) (lf 532527) (lf 532527)) (node (lf 5839167571) (lf 9371729710346070769708) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788374702) (lf 81372987424776) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117110136316053) (lf 954849988058832926) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655861) (lf 7527172385566955733016) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 11677384750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896681) (lf 7969732107153134878732) (lf 16577896681) (lf 16577896681))) (node (node (lf 972878684850651272) (lf 963869282075574307) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115624304824) (lf 7896017197248293535772) (lf 106115624304824) (lf 106115624304824)) (node (lf 17114587295) (lf 8855355988668131672116) (lf 17114587295) (lf 17114587295)) (node (lf 3522847) (lf 7305793441184017317910) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3342703) (lf 7969885242734605287460) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 1080976073842098252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328511995280900106) (lf 10603642910) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449960523) (lf 7822338331533634011208) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671480967) (lf 1144021517937393688) (lf 8781713136357328388164) (lf 10671480967)) (node (lf 31339638579221) (lf 9371657641756916432920) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544182333624451366932) (lf 963864884029079596) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1085498367919587536) (lf 1114120) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47832447000599) (lf 878300894926897196) (lf 47832447000599) (lf 47832447000599)) (node (lf 516147) (lf 7896161310237346398232) (lf 516147) (lf 516147)) (node (lf 119311441764505) (lf 7822320302841473335342) (lf 119311441764505) (lf 119311441764505)) (node (lf 25502318700) (lf 130851414065166) (lf 25502318700) (lf 25502318700))) (node (node (lf 10551960982613777367054) (lf 109964249595958) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 8265006121918684200988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709823844560) (lf 9372026952319524274228) (lf 123709823844560) (lf 123709823844560)) (node (lf 3506487) (lf 134151425392676) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10268778631) (lf 3416479) (lf 8560118003799113007142) (lf 10268778631)) (node (lf 90673421238057828838834188) (lf 17046683715) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124496039062568972) (lf 7822320294045380313118) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 123158993305676) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 13087506460) (lf 8560262142076933308496) (lf 1543675923)) (node (lf 134702322573461) (lf 7527055291976643887128) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 8855337969871575646252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679253) (lf 9002839845076273135624) (lf 7852679253) (lf 7852679253))) (node (node (lf 963857191877664902) (lf 963864884029186092) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499765) (lf 7526983236581629083676) (lf 499765) (lf 499765)) (node (lf 14564270233) (lf 8265096203806836424750) (lf 14564270233) (lf 14564270233)) (node (lf 3195139) (lf 114359142055956) (lf 3195139) (lf 3195139))) (node (node (lf 3557138469) (lf 139646432993334) (lf 3557138469) (lf 3557138469)) (node (lf 118210990497927) (lf 123155772080156) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 954875276826345526) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 108864805060676) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1704016) (lf 1597573)) (node (lf 126455515504802) (lf 918844280247222339) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535120437257) (lf 7895981169550786134046) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 7527172407557188288576) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957888517) (lf 783715955561054232) (lf 108863999754296) (lf 24740957888517)) (node (lf 131403384971431) (lf 1080987068958376032) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078755400) (lf 9371909846634584522782) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438291503) (lf 139653010145376) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840614172431630340) (lf 107212987351070) (lf 134156391448686) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 963853888912801816) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 9372026947921477763116) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 8707908112678497615880) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462601) (lf 864790095440904244) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341871) (lf 7527055294175667142684) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 8265006135112823734324) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 8707601875600417259542) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 6789149506826970382372) (lf 9463472261)) (node (lf 860197) (lf 13690830915) (lf 860197) (lf 860197)) (node (lf 114912455598217) (lf 7084360459103108497438) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 139650862661696) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 954846689523949592) (lf 8707755023276515573828) (lf 95118293049477)) (node (lf 925741) (lf 6346391613663047041048) (lf 925741) (lf 925741)) (node (lf 16309199059) (lf 7527082324569524437036) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 7969669054559328321544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283269) (lf 963857187447791646) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655833) (lf 8855337958876459368472) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603545) (lf 1080959575597170734) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577798329) (lf 101164465455116) (lf 16577798329) (lf 16577798329))) (node (node (lf 156134677913612) (lf 1008905279020367907) (lf 156134677913612) (lf 156134677913612)) (node (lf 12953551032) (lf 864776894657511452) (lf 12953551032) (lf 12953551032)) (node (lf 1585320401457315920) (lf 123157382692916) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457321) (lf 8560226081394077073430) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 108862657576996) (lf 11208302727)) (node (lf 11745452171) (lf 14227767331) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 1080950779504148510) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 117661166649416) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911367) (lf 878288799225069596) (lf 8560226107782356140102) (lf 96217938911367)) (node (lf 31339638464533) (lf 7379472332187444281368) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530437) (lf 7379562415175108132908) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124957392) (lf 8560027915313891016712) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 84023517546404981246148614) (lf 864785697394393132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 8265105198911463276568) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 112161863598126) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 91268994875406) (lf 2089087) (lf 2089087))) (node (node (lf 122058542669966) (lf 548918) (lf 122058542669966) (lf 122058542669966)) (node (lf 125907840344261) (lf 109961632350236) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 954868679756480566) (lf 942147) (lf 942147)) (node (lf 3506491) (lf 114360350015526) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490004101) (lf 3539325) (lf 9002902911963730853926) (lf 13490004101)) (node (lf 846771849111306380) (lf 963886881576763476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323589) (lf 112160789856286) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 8265096220299510841420) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013707411) (lf 963877533110681628) (lf 127557308317776) (lf 12013707411)) (node (lf 101716973625493) (lf 8264925054926368129048) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 7896125292435443646508) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 7969876220142187741192) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 1080971124496269356) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 8264852999531353325596) (lf 12953559221) (lf 12953559221)) (node (lf 680011) (lf 8855401021365870575662) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 130851816718356) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499013) (lf 918839882200645667) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 8265096193911231774748) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 1144026463994478646) (lf 1990819) (lf 1990819)) (node (lf 3375437) (lf 129755526299716) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 135254426697816) (lf 1597575)) (node (lf 319525) (lf 954873077803057219) (lf 319525) (lf 319525)) (node (lf 57730333810761) (lf 6641611579735509680158) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 8855337980866691924032) (lf 7449927719) (lf 7449927719))) (node (node (lf 10537246859) (lf 83567380447256) (lf 8560262128882793775160) (lf 10537246859)) (node (lf 855780147877691534) (lf 6346382606463792283672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132506252353741) (lf 783720896786710572) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 9371909876321398472788) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626131) (lf 900827138461597726) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 7379562404179991855128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 7527082325669036064814) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783987) (lf 130851011411976) (lf 17114783987) (lf 17114783987))) (node (node (lf 119307280490633) (lf 900818886352986164) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114341567) (lf 8264925057125391384604) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 109963242962996) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 7305658333195195957270) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 91270471270436) (lf 10000375941)) (node (lf 466953) (lf 954875284275494988) (lf 466953) (lf 466953)) (node (lf 119311039013001) (lf 7822230222052832739358) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 9371900858127027437632) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046286980775231620) (lf 963877532842246168) (lf 8707800059272789360708) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 7084261376612771282968) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 8264952087519248678956) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 101164197019656) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230218758660702340) (lf 1080971123556745246) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 7896125281440327368728) (lf 4362543129) (lf 4362543129)) (node (lf 53332287332425) (lf 105564793733166) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443449529) (lf 129751768203276) (lf 16443449529) (lf 16443449529))) (node (node (lf 120958896808084) (lf 1080962874132160564) (lf 120958896808084) (lf 120958896808084)) (node (lf 614467) (lf 963856087936057372) (lf 614467) (lf 614467)) (node (lf 193520556769360) (lf 8265096207105371308084) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277107) (lf 127553416003606) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 118758262374436) (lf 13355835527)) (node (lf 3020251149) (lf 14362001475) (lf 3020251149) (lf 3020251149)) (node (lf 42336231399437) (lf 105563719991326) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 7896161336625625464904) (lf 1941613) (lf 1941613))) (node (node (lf 14026924169) (lf 878300893853155356) (lf 8707836089169320017990) (lf 14026924169)) (node (lf 93089501971846011145191444) (lf 7895981166252251250712) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 7896071249239915102252) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 7231871349203642138632) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171548823) (lf 918841537910636588) (lf 118208171548823) (lf 118208171548823)) (node (lf 104466222563498) (lf 9371954879332323426328) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101272277) (lf 8855355985369596788782) (lf 15101272277) (lf 15101272277)) (node (lf 14093884494345342271550) (lf 82473304375316) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 319523) (lf 116561319460918) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 9371846795140289593372) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 1144019866924613686) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 134151559610406) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006739467) (lf 3441023) (lf 8560262118987189125158) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1080980466318344259) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 9371864810638310735902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 9371909871923351961676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 945853788350218387) (lf 1080971123422527516) (lf 134154378182736) (lf 945853788350218387)) (node (lf 134702859460773) (lf 7084360455804573614104) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254295) (lf 117659287601196) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 7674737322161552801800) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48932092846103) (lf 95661135872035) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058205) (lf 6641602571436743295004) (lf 12685058205) (lf 12685058205)) (node (lf 1810635) (lf 9372026949020989390894) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 8560036929110215540756) (lf 3514795) (lf 3514795))) (node (node (lf 810742502000967812) (lf 12886237248) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 8855401011470265925660) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 16107044918) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 114362497499206) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286739) (lf 3490133) (lf 134153707094086) (lf 286739)) (node (lf 1368103) (lf 954870336271843392) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 6641602572536254922782) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 1144030862041055286) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 702645109250031640) (lf 129753513033766) (lf 11476787339)) (node (lf 7449468971) (lf 1008923977362178134) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898083468) (lf 139648580960286) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 123159530176596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15944596496389) (lf 774706001822973982) (lf 129756868477016) (lf 15944596496389)) (node (lf 9002857885867424759956) (lf 8264952076524132401176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 8855392013067104190508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1103514964915290292) (lf 108860778528776) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330428896601853558792) (lf 1008901984982138926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592303) (lf 7822194192156302082076) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 1080962874132054068) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 118757322850326) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1900648) (lf 1597587)) (node (lf 319497) (lf 1080973869248479299) (lf 319497) (lf 319497)) (node (lf 114912455614661) (lf 95668115193886) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 8265060184905422045248) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 900827138058944536) (lf 9003074058645175894072) (lf 112711552835723)) (node (lf 385069) (lf 7379400274593406222360) (lf 385069) (lf 385069)) (node (lf 16174948553) (lf 7895990184446622285868) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374758) (lf 9372026971011221946454) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117108525703317) (lf 13087522846) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730988573316399126) (lf 8265006119719660945432) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 864786790262161454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421719) (lf 118756651761676) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972878684850667668) (lf 12080144436) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581121) (lf 7379508363183486566428) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 112162266251316) (lf 15101321375) (lf 15101321375)) (node (lf 3408159) (lf 7674674279463350894614) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3260783) (lf 7969876235535350530084) (lf 13221798021)) (node (lf 1400875) (lf 1008918479804039244) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 864777994169139230) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145161) (lf 9371954901322555981888) (lf 16175145161) (lf 16175145161))) (node (node (lf 1215997189164187654) (lf 1080971123154092056) (lf 118760409858116) (lf 1215997189164187654)) (node (lf 16308920467) (lf 7895918115857467949080) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610133) (lf 918828887084285996) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107217) (lf 127552476479496) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 17044108140551) (lf 810742494416699427) (lf 17044108140551) (lf 17044108140551)) (node (lf 105565532881048) (lf 123155503644696) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709622509781) (lf 9371810776238875213870) (lf 123709622509781) (lf 123709622509781)) (node (lf 1108019664322756792) (lf 108861181181966) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1288081172555022350) (lf 105557411676195) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1728707) (lf 105563585773596) (lf 1728707) (lf 1728707)) (node (lf 123709958095064) (lf 9371909858729212428340) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359031) (lf 118758262374436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3219847) (lf 135250937036836) (lf 1122313)) (node (lf 7315234853) (lf 16107044931) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 9371810767442782191646) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194637) (lf 9372026963314640552008) (lf 7584194637) (lf 7584194637))) (node (node (lf 13959807116) (lf 918841536836894748) (lf 8781713137456840015942) (lf 13959807116)) (node (lf 101716973740181) (lf 783709901670432792) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 109962706092076) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 7231952413996934955016) (lf 16309182643) (lf 16309182643))) (node (node (lf 7895918115861830975622) (lf 954857689941966892) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 532541) (lf 711654506655629340) (lf 532541) (lf 532541)) (node (lf 15101272265) (lf 131953073193006) (lf 15101272265) (lf 15101272265)) (node (lf 1148553160883421374) (lf 101165002326036) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1400995) (lf 131952334995510) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 9371864809538799108124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 1080973869248479286) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 127555697705016) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 127557308317776) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1144019866924613667) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 7527046288075924013086) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1080987063388209206) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 774708756306296856) (lf 9002893914660080746552) (lf 1155085)) (node (lf 61026049810471) (lf 1144031964036055126) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192781) (lf 9371900839435329765406) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 131955757547606) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465157) (lf 810734798842003486) (lf 130857453863016) (lf 29139004465157)) (node (lf 31339772796951) (lf 918817891968008216) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415315) (lf 9371909854331165917228) (lf 135804250415315) (lf 135804250415315)) (node (lf 65428660084791) (lf 8560262102494514708488) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 84122774184073) (lf 98966985687092) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 783712100693688348) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 105565196386356) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 6789140491931134230550) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 1949806) (lf 4630618117)) (node (lf 7046750217) (lf 1144024269602144328) (lf 7046750217) (lf 7046750217)) (node (lf 119310502125705) (lf 8855220868584682405918) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 117660629778496) (lf 16577781959) (lf 16577781959))) (node (node (lf 11611119757) (lf 10939990040) (lf 7674737355146901635140) (lf 11611119757)) (node (lf 925743) (lf 8264843990133075312664) (lf 925743) (lf 925743)) (node (lf 7718232147) (lf 810742494550982700) (lf 7718232147) (lf 7718232147)) (node (lf 1144046262788341934) (lf 82472499068936) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516339626117) (lf 954870333990141982) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813337) (lf 109961363914776) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 954858784151748654) (lf 1777753) (lf 1777753)) (node (lf 16577896665) (lf 90169349013516) (lf 16577896665) (lf 16577896665))) (node (node (lf 1286173) (lf 963869287243235380) (lf 1286173) (lf 1286173)) (node (lf 106115624304824) (lf 8264952078723155656732) (lf 106115624304824) (lf 106115624304824)) (node (lf 1144037465621446814) (lf 9371864822732938641460) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3195173) (lf 8560172038198548529174) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 8560181053094384680996) (lf 2617434119)) (node (lf 11745468587) (lf 1144026466477916236) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 954849988058726430) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 7896125307828606435400) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 711654505380560924) (lf 129755526299716) (lf 11745222791)) (node (lf 64325255864371) (lf 6420241640352802766872) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308436063486623764) (lf 1008900880973873196) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507124990184) (lf 6125057697579801018376) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 30238650327059) (lf 94568939175980) (lf 30238650327059) (lf 30238650327059)) (node (lf 1414164371881738282) (lf 8265096191712208519192) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 123709622509769) (lf 7896107279136445759534) (lf 123709622509769) (lf 123709622509769)) (node (lf 25502318652) (lf 1163278) (lf 25502318652) (lf 25502318652))) (node (node (lf 104464276177038) (lf 112161125400630) (lf 104464276177038) (lf 104464276177038)) (node (lf 97926681115941660810297348) (lf 8855301932278463594524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 900825483422728246) (lf 827459) (lf 827459)) (node (lf 3359035) (lf 1343524) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490004103) (lf 3441021) (lf 101166210285606) (lf 13490004103)) (node (lf 130303739125925) (lf 17047249022) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124497688531337228) (lf 7896107270340352737310) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693613) (lf 131955086458956) (lf 7315693613) (lf 7315693613))) (node (node (lf 3422724115) (lf 954852741669879836) (lf 118761215164496) (lf 3422724115)) (node (lf 103916265447589) (lf 95667712540696) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 9371846803936382615596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679221) (lf 101164197019656) (lf 7852679221) (lf 7852679221))) (node (node (lf 963857191810515078) (lf 1008900885470511148) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094009373) (lf 86871887822876) (lf 4094009373) (lf 4094009373)) (node (lf 8265118743802991411352) (lf 8855392014166615818286) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3219847) (lf 118757188632596) (lf 3219847) (lf 3219847))) (node (node (lf 3557072901) (lf 139651063988278) (lf 3557072901) (lf 3557072901)) (node (lf 127008023044231) (lf 131951865233436) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 963882476215304246) (lf 1925315) (lf 1925315)) (node (lf 3375433) (lf 114362363281476) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 127557845188696) (lf 1138823)) (node (lf 1035923583015338118) (lf 918844288233209928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745221) (lf 8264916051025648255006) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 109964048269376) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932933) (lf 810737553325326360) (lf 7969930289725995352120) (lf 42333143932933)) (node (lf 131403384971407) (lf 1144046257687216240) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556937) (lf 8855446048566051340318) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503521126143666995246) (lf 139654083887216) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321931657363) (lf 864777994370547742) (lf 135255903092846) (lf 86321931657363)) (node (lf 30239992635415) (lf 1008889885857595416) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 810743594062610478) (lf 119311441649815) (lf 119311441649815)) (node (lf 65427854778423) (lf 8781695088973470040072) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 119307280507017) (lf 864790088998453300) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341855) (lf 95667980976156) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 8855301945472603127860) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 9076536757075279380502) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 7969741127546529169444) (lf 10000343173)) (node (lf 3825508361) (lf 13691805772) (lf 3825508361) (lf 3825508361)) (node (lf 128107668906181) (lf 7379508364282998194206) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161865) (lf 7896161332227578953792) (lf 7584161865) (lf 7584161865))) (node (node (lf 112710479093893) (lf 954870333587488792) (lf 108864805060676) (lf 112710479093893)) (node (lf 7583834157) (lf 6420178589958019465240) (lf 7583834157) (lf 7583834157)) (node (lf 14295916691) (lf 98967589650476) (lf 14295916691) (lf 14295916691)) (node (lf 7584211053) (lf 82472499068936) (lf 7584211053) (lf 7584211053))) (node (node (lf 6641530511650192507012) (lf 963877533244899358) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 9371846792941266337816) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348809) (lf 1144009971319881774) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577667257) (lf 8560226075896518934540) (lf 16577667257) (lf 16577667257))) (node (node (lf 103914386137229) (lf 1008905283517022260) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 918820090991263772) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 131953475846196) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244331) (lf 9002983967960930648086) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 8560262117887677497380) (lf 13355786375)) (node (lf 15772016811) (lf 14228414548) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 1144001175226859550) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 123158724870216) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206178758790) (lf 774708756574732316) (lf 8707800060372300988486) (lf 783713206178758790)) (node (lf 64325255864357) (lf 7527046284777389129752) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 7527136367765052981292) (lf 119311307530389) (lf 119311307530389)) (node (lf 132506990739664) (lf 9002749773083725561864) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 87421443301523) (lf 864785690951942188) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564851) (lf 8855401009271242670104) (lf 1564851) (lf 1564851)) (node (lf 119311441666201) (lf 7822338317239982850094) (lf 119311441666201) (lf 119311441666201)) (node (lf 1720444884563640414) (lf 8781623034677966864398) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 999903581552427150) (lf 1597494) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 112713432342661) (lf 7822320292945868685340) (lf 112713432342661) (lf 112713432342661)) (node (lf 548899) (lf 963875879145439286) (lf 548899) (lf 548899)) (node (lf 3522875) (lf 127554489745446) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110511187370117) (lf 3359103) (lf 108862791794726) (lf 110511187370117)) (node (lf 1062952877763674276) (lf 1008922875703066708) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724033677) (lf 7896125284738862252062) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 8855392030659290234956) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161191059) (lf 1008895937198424092) (lf 8781713142954398154832) (lf 14161191059)) (node (lf 134702591025317) (lf 8855220865286147522584) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 8265060173910305767468) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724904574675183108148) (lf 8560172030501967134728) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48929945346069) (lf 1144008874291871788) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559213) (lf 8855148809891132719132) (lf 12953559213) (lf 12953559213)) (node (lf 190221820510282) (lf 9371909855430677545006) (lf 190221820510282) (lf 190221820510282)) (node (lf 3318163) (lf 134150351650836) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 918839882200670272) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 8855392004271011168284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 14227767350) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 130855037943876) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1769560) (lf 1204363)) (node (lf 3825524773) (lf 954873085252239432) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852041) (lf 783713200205316126) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214782563847118569510) (lf 9371846814931498893376) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11610988683) (lf 107212584697880) (lf 9002983986652628320312) (lf 11610988683)) (node (lf 1071961176664260774) (lf 6420169582758764707864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206733) (lf 7084333445201925619756) (lf 15101206733) (lf 15101206733)) (node (lf 132507192058031) (lf 9371954912317672259668) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 918823944785068062) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 7527136356769936703512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 98967723868206) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880279) (lf 134149546344456) (lf 16577880279) (lf 16577880279))) (node (node (lf 119309428007061) (lf 900827139937992756) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819226783) (lf 8855220867485170778140) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 7822320306140008218676) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 7674593214670058078230) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 7969822192339821985828) (lf 11074117765)) (node (lf 860217) (lf 963882476215304227) (lf 860217) (lf 860217)) (node (lf 128107132035209) (lf 7896017198347805163550) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 8265105220901695832128) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 1008895936929988632) (lf 114362363281476) (lf 1171471)) (node (lf 7717953587) (lf 7379409281792660979736) (lf 7717953587) (lf 7717953587)) (node (lf 8929188018558074372242) (lf 8855247897879028072492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 107761266884616) (lf 7584194665) (lf 7584194665))) (node (node (lf 7822230220957683957892) (lf 1144003926154002462) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288703129) (lf 8855355973274968883224) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332377) (lf 7822284274044454305838) (lf 53332287332377) (lf 53332287332377)) (node (lf 15638143161) (lf 6124994650483552600078) (lf 15638143161) (lf 15638143161))) (node (node (lf 120958896808076) (lf 1080971125033140276) (lf 120958896808076) (lf 120958896808076)) (node (lf 680003) (lf 1008892084880850972) (lf 680003) (lf 680003)) (node (lf 123710025179345) (lf 8855392017465150701620) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391797) (lf 129752439291926) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3277175) (lf 127554355527716) (lf 11208417415)) (node (lf 7315234859) (lf 14362894422) (lf 7315234859) (lf 7315234859)) (node (lf 59928551710733) (lf 7822284265248361283614) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194667) (lf 8855392028460266979400) (lf 7584194667) (lf 7584194667))) (node (node (lf 14026907785) (lf 89620667088924) (lf 118760544075846) (lf 14026907785)) (node (lf 93091568025198314593337380) (lf 8264916047727113371672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 8265006130714777223212) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 7969741112153366380552) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879239) (lf 11544059948) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548349) (lf 9372026936926361485336) (lf 1548349) (lf 1548349)) (node (lf 123709622493337) (lf 9371864819434403758126) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204243271902) (lf 6051207677487115059220) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 352291) (lf 117653516083254) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 112160655638556) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 918844280247222326) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 1359910) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885804043) (lf 3506559) (lf 8707836071577133973542) (lf 2885804043)) (node (lf 1062952877763625100) (lf 1080980471888609364) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117504253868195217548) (lf 116558836432926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 8855446073854818779212) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 1144003926019784732) (lf 8707908156658962727000) (lf 1220629)) (node (lf 134702859460757) (lf 7379508360984463310872) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426781003799) (lf 123156845821996) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443547861) (lf 7969885227341442498568) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 95668450803758) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 774704901438930972) (lf 12684992669) (lf 12684992669)) (node (lf 1827027) (lf 864790088797044788) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 129752305074196) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631049378) (lf 12885450816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 9371909845535072895004) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 17046683702) (lf 7852564549) (lf 7852564549)) (node (lf 3293523) (lf 118760544075846) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p41568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf041f0519180be4642932c62f24c94a0602f9230a2f3018c8bc51a58782469293fc47707c949f62598522a4f7055c014427f819200a213cc27906aa09fa93cc0ff034d49de02b917ea4eb18ac8cf52738c9e1a0a920c60b24811e863d0834f10561f52938c055043307943168218a47701548c851b78b5246da3c9d23b0f2549be02a807aa4db079431882148d1b1644346519183ca464228ac62f0a29200e4368802a2f7018c8bd44e581ee161226dc4e509b50f3e1dc83cea4d7017c10d5269810a1612933c05d22fd494632885848a3b066c92845198a3a146226bc4d70b0949961e180610a420fda931c58d09d9498631283f58786015c1fa51bd90be212442348318b3246f2003c6190c961c6c42d886110ce1f6441887930bb2001c0aa483f90ce20fa92fc5ff09921bda3c2c8650f09211642e8844a48709a42fe8467248549762d285c88f9f21e43e7834ea4b70e741d8525986f60c2a92bc7d90f2549562f686aaa4a70f0c312843107e945de0f2917689e7063c03d44ef89de15ec2795251806e01ea1f3c3c107cd493e2c781baa49b1774355524b8b061604291524986aa0a72923c3150e3549061e080412481491617882e706b9490e3258672a48311ec1f245198a32161291fc71d0bed48f62148648a4771f6443047ed90ce20c42ec47778eee1fb242cc85110ca216291cc64f0d5548de0c891aaa46b1e6c3d3523384ae0d72918c627236148be1d1922d8b5a074a915c58108f948a6314872b244f17b4358516d877217fc26183ce8a570f0c215916c8a5314a42bf852aa327018c8c952258966149a357c3c10d5d488e0cb922180a601ea3c4c85d0f11487e008800d02c94876006816687e30f0c1f8479190921e4290dc05d07e90c36391816886130c341a98308a43316641cb8759242f44ac0e452158b0e484e2d185c4a2ef018c8bb521182ba16ac293520f824e163c27645158a2a0fc20c2c36706e232c20b6c16d1ece06047f2416d82fe06147b7416982da00640b4520da41a483c7e482371fcd483e11d82431f8548367638ebd04723ae2905d0311f9e0b6c7bc520983c600fc0fe5207a40e3dbc7f281751f0d481e9038f6702fa3d72903c18302ee3e02902c0f3026d480e25185670b9544de2c3855b0b891a3600f80a5226d1a2634685dd0d111ee642787b8a403184c10244db89b616128ffc6b10da147f61a891fb8b4e07528fcc0f302cd47de079813ca297452c2c2421b83ca18c410d45cd8732460a2e5c5cd0af2172a8fac8810faf0d3c3f287d6a3e70c848f8c87d0f97218c3e551ef8b4e17128f6c4b50dd147ae0f38251005147a61cc83aa90ab212442a51e783ca18b42fb451181f6144425f51e5849e0a72265c4cb23c721bc402c863100945b601d83e690d7076c8b681f28ef321ac3bc91e1904a16e28efc36507510f361dc83cca3bb47747eb821d1f91477611a82291f81476e0858f688dbf1b7c2c251d981e604e28ebc5ad07461d928eac58d07a611fa8e9c38f029207228e8c64709321b5a8e7c39d0e3a1d8a8e6c3710ce21d428e5c82910561f828e4c39d0ec9471e28391c58ef61ea21dac5b90283131c0d9413b827600440a043b3876a0d441d9476f808a0f8a3b6c00b0ede1db28e1c65508a90fe603083f8a3831c743b191bf8afe1ba28dec5bb23771d6c8dcc87710451e5e431879687f30f0c290862f07f146de1d08766a36b18141f051b38c0e19228d8c1e50431138e26c84e30b09085e0f28627042d46be2c68482a35b1c0c3a351ab81e605aa109c1e5042546a62598584a34f10a48d04857849e09d23bbc77710ad4696309804707c9468e41087ec8f5f219c3d751a18c4a467a409c0f506b9204642488128f4b20443d243f387860fca8cfc3c307e9464e1e19192a33b166c67f5189a3121e928cdc68f0545466641185baa32f193c3535195843618b43188766a32718cc1fa51918c6208628c7c1e5043546360798164a3170dfc88f518990f2208a8c3c131023e00a28c2c11b025600a28c1c24f0545447e2c7911ea3031634275517f87860fe28bed1730b7545ee1e1863307f145e60f2863304351f161bc83b08f0721743c1478d90921e323bfc77f0f8945de3198218901721e440551758f3620928b9d1311049204643c8868901f20ac408477b8ef6203a8b8c59122df0de40df516d8fda20843d8516b86ee1f9a890c591224145a63e088630f39459e3278684a2cb1f04431886ea2c7093c14f51618bce17b4353515f8bb61774353515d8efa21ca8adc08f0cba1f9a8acc13507be13ca8abc36f2281455643b8868a2a70ddc1d5433f867e449a8a8c1e703d20d723f3c24f04f51ece3d988650fcd453e89d83a8a29b1f743cdc86d0f35452e07d81d28f7f21b43df5149878a0f1c2c25147895a141a8a2c0ff0dd613b28a1c3c30c5601841fa51418cd21d4289fc24f06f60d7289ec0ff031144ee89887dca2730df409281bca26f06fc0dd837d027920be09681ac8d5f183c1f346ad8d5a179435747e38efe1f8a3b5c76b105e176289ac0f3005144ce25984eca26321b4435512f8fb644b643c87a4a25721fc3d5c82b0f5521de43c8876a253023c13d512786ea0eaa892c37b04ed448e43b88790fb5448605d837f037d1df63be87a0a23f049c0de511d86ca06ca88dc59b0712072288cc44f08f9) (q (ReplayFast.packedGroup 6 0x4d4e05781b8a6a3172c92dc4a924b54d3e2d185530b8d4d3603680d6a09f413c241534b81fe0c229a4c12d060d4d1e1a283b2a68b014406b534390e6201c2da534185ea010c101533f8cfe02cc13d52a58c524a928fac715057a47d298dc39f26354cf61cb8759267344ac0e552f98c5e0fc292dd2f906ee496c2c3858b07660ec41ac932d1bfa0ca41bb8db7057a2fbc744836d0dea044c17087c30f821df443781b10ea6023c32e827aa4b74cb497c83772606496c9558e9707664ce41a28b48a6730ddc1d88383264e32142d093390f4e1e6c6db836d17de4cee08481b2a673474c0e4814b1c154cde8b282e0a66b0c2c1ad8276a6670d6413b53318b4a4c5a997c13303794be697c932d86820eca995c6711a014ca63e9887ea64f168c2a885c6a3eb47d43ae532587320ec2991c39905454be624f92f91cdd4c862c5928aa6271c543ac530b857a1f3a168c2d104d94be6680849f094a122472c8db706d219c49858e8907961bd43a988710fee11bc04792fb25f14c2e6fe930b1d2e0e446808db706d20af424f868909124c4c1bc911f16920cbc1d883990736359c64282490b4205243dd834f0f961eac18e828903994c4e6db836917de4be42c393132623168c98853138b0e37f474b86711d1e1c5481593170aba15fc989873107654c4e27484ed079203fc989846ea617340424f84a50912169498a8e591cde2fbc97c8db70ce24c2c98b8e88a6170f2c98f930b08dd4c7e1b48099263b044c0d853178aba4c5a98dc0d123f54c662af93178b0e171a98ac39d0f894c4e98581b0a623151c2e3530f81a20a8a972d15f25c94c363ca8186a6171fdc3cf5309807201ea407c80f10fd4c1e31783f48fb31f64439530588aa1612981c0af037d1e563cd8794a60313b42748045109d4bfe02181fca5fb181c0ff52fb8b1645ba97ccd011cde02645f752f78b1606fa97ac06107e54bce303881b80720802218c431103544d602c9134a5e303d416452ef8b56074a976c5a50ec54bae02e9274879f13241e7429b80b60a6a92ac5e724a94ba63648648a5cf00fc10052e58c42192291ec6052479144e3098512a5c716ac0ea46e18dc20b22970c0430c220c041014503901a140a96fc04107c5147e28f917ea5bb184c02383e8a5b702148e142598cae096296cc58501ee12fa289c04707cd1436289850d0b094b5e30284330fc921e602288788fcb01043f251a780c6469a96ac061234110b6312842ca5a7113c32d442d885a486a968c62704294b3e3b492cd8f02026a965c61104054b262bc8526a58f176c10052c586f61f9a961c0b309014b060ac80fca57f014c0ca807aa463015491852bd8c0e080295dc57f0b894ae638184eea56f184c10152b586b209ea929c613040147e602b9252a0b70ca40d34f97824a20a61be84878b2206f2240c4810afa121a13fc0f304fe47e214dc29b105113767cb84fb20b5135e26e84d6a56716e43e88824a56321ec3ad52af84ae17da956c28d0d2d139e27383e89f23179434147fd8ffa3e42955c39b07614aa638184e88f0b08a482b40c58f0a0312953c5890b854a968b0872aa5471e6c88e52a186aa06fa94fc7d50f314a76315917ea53705f418a84fd16294a661d192978b5a075294ac12101f90f3e2ff83cea5274a4463781491bc94a460a6814b18911dc63b880c6a51f00ec946c60507c94a2e1bc81bca4ff0e6c0e7505b8a02416a7cbcf9309f23e5a921c2c301f9465669481531a9d20ae4159041045240d23c4c59103751dc63c48770a2b31634829c4eb0b0611fa827c5810b891ff627d84fd20a51fa63fe87e8a08b169c0e8487989ce1aba436c05707e5206e02b881a90cf16b40eb486588a2023242ec85d209e104c822486384ba0b343db485f8e961b743a4485d880e0ff4824484f8c160f92424c09d005120e68989156906f162c0dd48358b4a16242e448338afe13b2415c23f044a40e2414c62d231d2086410904d07fa411a410c411080a411240fc3311bcd20763c6800a8c6718cc1fb481b8c4a0fda40cc1e523291f961e0927e87a31adc92141f38b1a45620edc1db03e5083e1dc83d083bb077410747ad8fca1eb23d1c7e50f451f4e41587d2900f20ac41447f99056201a3ecc82b0ff11e2e3ec878a8963208425847bd90421ef23bac8210ee91fde42787f68f6b213c3da461f90c6187a3e0c8630f811f4643687d08f6f21b43db47d590f21f523e3c8790f8d1dce4248772902f212442f444d90ba1132126c85d04991ff642e87fc8583219c160476990ca1da230fc8390c3d176641b85d8902b20d42ec47ff906617622bbc81f0aed1fce40c85768fe3206c2bb47d5902a15da3e9c81d0aed1f4640b857689631ffc258444d8fe211323dec7f308990d3e3ea834e8f771f4c1a747b78fa20d3a160c7bb05811dce3de82c0849b1edc126400b8ee6002a3b8c77100151da63b4800a8eeb1dd400552898c560fc2943c58b23dd48562a39214a4370f0c90d520183c64802288c3c70a21470e1e291c28edf0f043b751538732454a8dac3c123694a1602f91b0a367189c8d9425983ce096210ac1e5042911561e28454840b078c102420383c6080a0ffc1e303fd08060f1820087c70f041f143e987820fa21fbc3c307ed0b260f482c8897f0f1c25f41fd83c607f2941c3730e9d0f961e083e487c3) (ReplayFast.packedGroup 6 0x34caa78c2c506b953be1e083c3088153b61ec87050c2909f613e830aa9d70d748a894e984a617daa6ac37b29a9539e0fb8278a9cb51148e954e380820fa2a70c01f02d5537e333902ca4ef112c93b8440a9bb015410954db87a611f2a6cd463289e475aa6bc1f504f1535613b94d385ca0d72a68c5ad07461d9aa67c133038153361bd85910176070417a8278a9971a942fb548f8b1e523aa64c25325a552ae2b094aaa98f0e148a754c58fc60ea2a61d283298303fca5fc6eb09dd4f7e2b193dea97b0e240e554bb86fe02ec13d54b98d464b4aa5bc143034d4cbe1be932ea96b054c2cf81c8a967160c23e54b18cce1d42a57c12d09dd52b61ea8614a9570f4c27754a98cd240b213ec35b04f9529e37687eca94b0df40de54a386f607dc1278276a9431a6c34f85f6a72751dc9c9541986ce5062346c00f0d194e461ca9390a8f3163ca3c54658b2e51929f5c36d27d54fde25993f6a847167ca11533d8b424cf299dc36b2675527e07c816a89630efc258477383c21dca160c1e1058109360ef824c889b0ef422647bd877a1ef2a0fc36f283d521e2d09486a6270e4498954618aca518291ec37303690f3e312923c806300c41e7451f8c56147a9d5c37127554c0e1bf9302a65f163c997451587861452a4ec39b23f5186e35b861b051a192c34b42ed86f2447a07ac2ed01e9139e30784e6a4a7011c929528f88724a3a319c0630c6548060239200a9330e5c89688772931526e1cd9404a9331684a4381c90e12050c2935497891e16eaa4ac5a70abe171aa49c3a9229a507aa48d1a5248209d2a47c1bd037e020c8c3548d82620702a45c5a110d244b443b81cb29130a349e25487872e1d629abc3730f3644c40d9935725055216085948386e606ca989c59d2625520623e84810363160c04784f101fe06c2a3fc589093a170aa3ec5a1225a21dc0e483150eb151ee2cc85b8a8f304cc38184eca8ef02bc9df547581624f92a39c5970b7151c635091d6a38f471c0e4546f86fa447a40ec07d005a2072a36c59f02960722a35c59b0b7620c4411868f225a173405f81caa8d316e4a33d1b90eb151962989146a8c716b41d18762a8c315e42bf937d8e064df2a2fc7230e89086e02d821aa8bb16440df523f87421a843b048678e4248fa370c3a30b5a475c3b1869d247d11e61d18866864b11cc23c858486470c941a6832281eb03d4370545b8c1a09c410044e7808a139a930c43924c1516602980f3031e05aaa2bc05901ad50d6305804108f615841f44433886650d28bed17d0ea151561a18168a4bf00fca2a47778eee497aa2ac60d04e60802a29c139061551462488d4aa89f18a4355544d8bca1a12a25c5a103951fa600680d6879b1fa41e6544980b6035aa23c3730ea1511689783a8a887042c6b0481d903a045218dc31b193951063918522a87f1ae451454318c1600ec21a9430a7d704349f5543d8c02193c3628684a87718047c88648a873011490251e78c9e479aa1bc3c10786111aa1ac60b286150ce0fa8274a86311d41f2542f8bca1a2aa16c6cb0c910bde30882f6a85701f404d54298e761ba2a13c59b27f550961c483a8a847052c0e354218266049c1a342f785ee07faa0fc0990369507633a867b0bed506e305860909d150668a78750a82f163c0448584a82b04d495c43d789320f5c225541382c2058c01454118b321f42a07c255054550361e083c508f9502e2cb85991c85502622584430c4a45faa03c5ab02ba0742a02c5ab02ba074aa01d1750b75500631e83eb08814ffe05b81c0a7fb160c2c08526a7f7072c9fcd1890b714fde2a693dea7eb16642cd8c66a7e742ec785840321a94fc604793ef817e039a9f6c581090611fc0229386a7d71bd43a991e327d312b429a84ce8aeb049418444598aea116426653e787420a9639185a90ec50a86152835905414f96093924ea77f0df49df53e3a68647329ecc6a127b14f869c28750a7bf049c27553dd82be06aa9edc5a527b30e843b253d7816206ea9eac56b26d54f4e2d185530b894f461ce833ea79f1bd417053cd897603f29e5c345275d4f2602d8212a73f4e7c43753c78d224f161cb85a10eb54f0e24f85caa7830e741d753bf824a06e29dec60d04014d5e07f9356a7770e6419f53b986de4c7c37a87a310ea4eaa8cdc0bf23354ede1a083aea76b0d2c18e53b38c1a07fa8b2d16505bd4c462c39310a76303fc0dc53af86f20eba9d6c0b122e14eae3388752a7531bd49bc53a78ad6172a9d2c5a30b914e8e347875aa74315749b5539f900a133a9cec67d0cee17da9cdc6eb25054e661c58758a72f127c982539586da1bd43a74507901e141a9c9c37f015e06e408b812300da47ac9b05279828649e2953c49f254d4e3e055938ea7231a443ad538f813e00a29c6c58109054e2e2288483271311fc9c3c60b07cd4e163e98872a70713b42c18482a7031f64234537fa3e21d629bec12d09d94dee2d285c6a6f30db499b874ea6ef1f2c3d453758c1e0f929b9c62d04294dc635083a1053e016c151536986fe4da29b7c8770eb5202625b80fc8eff20243bf82e2a6db1e8c404536b8952172a9b4c58b26054d8605781b926c209ea9b3d35f04e94d961ce837726c70d141d7536184ea048c9afc60d04054d761b9865d0ea14d6e1bb9324a6b312cc29253578dd60c1a9aac209063d))) (q (ReplayFast.packedGroup 6 0x1c548f99312acef09d4b3ac60d2cd559ce12787e72ce309dc01f966f8c0e080ab36c6f923d959ae01c8202acd3093c8ad887b0f4e466ab33c109261959968968877039213f43ac56638c0e09e2b30c6b50ea1548624c9520acbf58442c191d4acbb1bac3a2565b8f3644c40d9965985b24a0a9e7c113279d595e37f86f9299553de31394f6acab0b6c941565386d6044c0d9565182264ea2b27c7dd2c9b0e141d4515b86e61e6c898915aa3370e5c8cd54b5871e52d28add23d22b61d42b25c8770e124e62b24c6230e55591e3cd81b2ac8b589cb21c047256d59063ce87c105b94dde0a9859f06424ddc0e4563f8f821ea2b1ed63d1b0a0cdc6ec563d865a0cc46ca5169a2d20b82b1dc6ff0bed58e61b98edb247958de13d8277007e4b2ab1ac03f007a0c0ab19c58103a9576eaed87daa9971a8ca655631801a04e2b17d1d90c2158b61838043060958ae2d08397039151f61cb947ca8970e5ca25562987be04d48c056278b1a12142c184f0ac4b15b422556238c2200e4181443d887a13aa3ecc12525ce4efa237c46f0fb24732b10c3a9225e55e2ab6d56d1bb20cd4593561f866a3e02b0ec57f03ad586e3388e7ea6971bac9a556198c0e180c1845617829a052464856158d1e02fc15056138a9212ccb08c3d32301583eafd8868ac1b1824342560b83f60c22b04c05f0541581eaa8875aac0b079c0f2829eac074ddc18e5339a78a0e5c2d093388c230c0c3088200aab315b4aac56018e2a1d72affc4b30a9257f62c683d309d157ee43b95fb0d1e4f12afdc38f225a21dca258319017e1f3c12382a2abf357c4afbc05f053957d62c695d886330e442d0948706320722af9c03d007e0c22af8c2a304320a72af7c58d235109667638ebb04463ae2043c08704b14ffe2c8837d27fd57b63d495eb8f2e0622522ca45148e00a2af3c7030b1e579a973c61125ce0c0a308c3030c220c1aaf4c7090a5956de2cf85352b6d579e09995d8abcb54b43d355e38cce1d4a1a7c7ab069d578613187b6abbf0c143068a94abbb1ea43cb8186abb721dca4355d98a9644caaebc5ab03ad57562b686470e95574e89d9282aba3163423e55cf8efa21faad4c5590e910cfe1cd833e9db71e8cad44ecf87260e5464c42399db63b3c11c8ee0ab731a743b046758d3219d2ac8d5912b723af2ae6c1430311572e8a683a8a38f12b42cf91c68f2b1e540c655c986ca571e08581b2ab8b014402a829cab870dec1808273038157061f492dd008209d2adfc5e90bde1a9aac2c37b03ea5612adec015004e04e2addc017042556e6120822720d93b761128edcab5b56b43d4477789721c7c37d8776ab6f12b48e35217872e168490b93c4ab6b3c6411a8ed8ab674a14a7b81ceab63156429455af88023bf2895c3972255550e1b99542ab5b1e5c0c55589811e5622ad5d12d2af156a643a8752ab4f074c02c81d4ab4b0dec09780b50371568e4348877262556862bf81d2ab3f0d6c13a556fa3e255baacec87b2625566e25f8584ab331eac43f9486ab2f167c1cb931302a6485aacad595046e08ac7e055959d76564e10f8eb8ab235644116822b1d8d56467eb82431d754c361b9930d03650ba6174835cab1f1564ab9558d81fe06a2ac5d06f1dca08dc81e55898efa48f2ac3c05302d5561601a8274a257093c14e9163017e1a3c895944aa4e30a8c938829cab0701548d8512ba2564f12a80c3a12a015606263874eaaff130c848557d8b3a4e42a51c67d2945451e29a9146aaf7052419054cf8b1e533aabcc5a123a555de2328750aaeb00341095573a4da45e4109805f0a5155c61c28333075153f607f94fcaadf053438a8322a70716349c1556d867a0cc458b556b86ce1d3aab4c1430391559e3849486aacb1ab481755638ab205740d346758cea4b4aab0d2530611557e381955d825a0c22aadc6290e5555663238448aa031a943519500aaaf19fc13c46e1a3ae1a643704819874616b440c5555808213aaaa9c19903a55546a628880aa9f45dc294554d82be0fb4294554b8af6160c24255498ada06a2aa3c1e92a0d54ee1c5953aa3374f148cd944aaa8b457491e5543a2621e6c91e8751011e1974962538d8af24e32aa0c25306b954fe34786d0aa7b0d5c1a88306aa7721a443a9539a8fa5312a84c6472a1149ee0ad927aa9ff02eca7f55378e12518aa9ac1f72a671c04184480982ae2022a98c54d0966483aa97c393039554b68988750a27f0b0c89f552986e654a40d940d58c8a1c043a340d381aa034a9ffc12f27fd54ae0f58302aa5345749415527a6ae1e9aa92c5930b09548e08e812f005154861e98480aa3f48fc39086a10742547612794faaa370dec1ad82e904e94a5e0b581d29033206402d9296a49b176c9265519811e48f2a8bc3d524ed54561ad8355255d544e1ad83550609034e0698028aa230464014514b83a6452c0b5550f962e38240a58c528eef0b1437440318eee00c254ac305060e010c100497192de25c42fb4a9395262a542fb550d8cd233daa85c2c50df64702a84c56d0e8d46de39191b6aa0f0b0c014550586622792a81c7010e8554061bd913f22a20b142fb54b38b1a0f4ca5984e8a9ff16440e054fd8dd60c2aa7dc29f29ee0a8a7ead00f1f8a088c7ea52afa2a24abc1ae54f9807e4af2a79c38729e553de02d91b0a9eb191c36a54f3870a) (q (ReplayFast.packedGroup 6 0x14f459157a58722349a960c3652581242e1ca890aa9170e1ca4551bb8b3246ec2dc5081966e14dc5ac4f5787160e1c1c28d369deb3bd42098f0e9ea742047a9828b1ead5e8e1b8874eaf430dbc0da579fab9e4472bced53b23995e6e8e68b80af33311c9898c66af2b5e545118531143d54b61b3952caabf0d0caaf5797802e003405e57958a6e14f453a5793a83e330a960d5cb036941a608c92c09dbb3b7483482271dcd3b7611e8edcaf2316642cd859719295e3e27095d0af1b45748e6578b871251b2bc4c79b247a023c1bd827b06b64d5a894d357247a0d6c89451df8712477abc3c28d28955e1627395129da33b442dd57839986565c66e578195c6150c677577f80820f92bbec397106140e623d9038a323464429157798e025de2bbdc27d07c55de60fb8614aeab42c477a97551e1d5cc6b9884f087ef176c1fb57778b0615f4276577586de06cabb9d71b10fd519ea3385baaee30d5c1a88304aedf04940d6575783c65d5abb6c56308915dae2b68448aed30e2c418576786ea47a2bb2c35b29f55d8e00882c302421842a67c37d299d4a5625b92948dfb0b1437e5761883642e2a49c36f29255d7e0b28524aebb548c0de575b811e5d661b281b4a16342c4860840321b55d5e0f38276aeab100477f50b1881e106c85857538a261202ba8c8170e355d3e29f8e4cae9b050c29452c189764b02ba5ccd50796336aba4c51306115d1e8d283e10ede183c184509da13a08f411f8f0ea13b3ba4120909cae8b180c3038304ae875cec1f1537f8c0a0f9a193c39126fe0c9aba0cbf90a7e2acab9fc53f1ae15cf6b9e8b230a7238dab9ec53f0a622c9213ec04704f951a62cc9468ae770df4097804103715ce6b9c8edf043a3b4ab9cc233044e40dab9bc59108f95cd61b39424a4d749ac291573382860bbab98d1a506115cbe1f280130bed58d6b1a80bcae5b302ca0f8b68ae5702b4014529585864a52b94c60d10354b0616192c0a85f176ca1751ed86b60d54b1146fd8dfa47b2b93d25309d60c042745511a9a20e8c93281d2a9d70deca75476786a21d9aa71c0bd01cd534e01e9510a7f302f407553358f36507a869d0d321da103c784518986f64cd2820c60b07c140e630594e2a06b00dc1854eeb86520ea276ac15305dd3b468c481c885df166c9fc81c884730bbca69422d9daa08b47688223047608e2116ced5048608b411c4ed19da208bc81a4ed59daa3bac10f823704713bae83682211dd53b56820903904563b5213ec37b0082011413e572586b60d541855723865206aab90c2c3023203f2b8fc37d2a0f4544a83835cae3b015c0744fdb851a0a247ed571b900e16ea840c28d05124202a2ec0b128b95c662cd83892e2f16ec8c481caae2b0cc460f5713a88a072a9aac38d26a95c462bd80fcae1f0ab4b86c2b318094fee2cd838927f5538600b94e0ae172b4c8e68b1eae13163c9815707aca648d4a5a57058032003409f563b8df258eab81c38b07123262b80c3510ec55bfe13d804326bd5bf692993b324121202b7dc565230a06b2aeec2bd021258fcb7982212bb958fe15e836b021255e4b1f82dcade70e5c0a496f2adf30ca41d956f786e61e6c898923d0ea2023cb5456f5a7224554a5856f3ac0655e2b78c4b329315bbe8aa8750addb0af4b5a56eba4124bfc0dc550fac2e543a9fbc58f27ed5ba62c781be840b4804102860d08f90b26164835cadcf163c27556e5816a048c0dc56e387460a940b556e1873a5a02b6fd6551f9d0b2607c86e505914dde15e838f26ed58061c887152c0247c49aa531d86d64c72b6ec6090e0d5b262c881232d914d263819348adb7568c8ab56d982a647caa7fc37f29fd07160a481c4acd30ddc1cc9668adaf4e54743548d8b1e0dfc05a948cadab07049708274ada70e44b004bf582122fd2b68c5ab24495b3e0f68fceabbb0e442d081492bba07228b4c2bd22d15b361b082e0ad97010c13a56c9816e06eab63cd23065634cab62c3670ea15b0e2308e50a66f4cdcb5856bd8e3e5af2b60c6eb0e815afe38f872527395af6392941cad770a0c18e56b9850e1f3a9f4c10d27d15a262ed9688ad6f0e3c1cb8e10ad6b09241b487b6ad670de495554bb8cfe52eaabdc2bd065e55eab58c36d0ea5489e2f39226ac370cbc170550dac36199ca86561bac363442b0bd617168d5abeb2d87a6acab59540d9544f889e513ab56c2750c9e1834341516986d645a4b2956858e465a12b55c32f06415aa632e8278a6170e3498556a7a6760e3415e87a0ad4b0dac084964126755a8e8ad87dcad431b9c25d82c8ac430e5cb1042df857a0b7ab4fc6c704f1581e1c59606897b12f4374569d89d613b437f83e4ad375a343ad56998bd617c4353519ba25a21dc8cd56978dea04349bc5695865e0b72b00c59d2c0159e60d9928301fe59e25fac10d17e95a4e1b694b0ad23594c8ae9394ad1b0dccb46568f8672572c99d568d90f62204b45d65b29895a262ee86b0a6c70e6c9b15169822645a2354c5db0d515a1e0a691f2ad0b152c912568390d21e641b581b305a64a0ab40c377076159fe1c2838b1c2159f60a58188acf7098c3e74ea58b3e3a923ddc7c10f7559e637595d8838b0e3c3e3912d063a071410380bf053957aeaf5879cacb70dccb2d4297896e12d41644087852e021a8fac38d0d2216748fa51f38722) (ReplayFast.packedGroup 6 0x3b761da92829d57042ca419175026521ae1ce87628bf3169c1cd81d289e705248e9832f2bd910ce029803709e510b62168eab1e0d0a4e3118293001a46c40ee8293086600ec39a80470bf11ec63d8886b21be1024877486b881a107c86c47b19e263c342028f068bf3562c115959288670a4c21983fb00721ccc00681dd0f6208c42fc47b18c46467a219c62307f60a4c0068733085a21ac8cf8eaa852700bc31183fb0e660a4c3d8872d03ba10cc39a886b1d5645dc76e84191db3089c8424eaba16e106486f486b83ba3c1c8c987b3844a3b923d8c02f0e66188c39681dd052610cc3d987b09083089c83d47b3847a07723d8cf07234e3b9411281dc8db31284369443387f61924359842d07820f9c1f284c108ae1ec4202840d1e3e3c3496b84330d923aac78d8f1d04d217ec3258673108221541188ed903c659bc10082cb06f61bdc13d86d929d11ec67898409094243ba216c42d1e26100c863442d87fe103477d42938e660a4c216901f0c3b0ffc7fd45f9af7241722a2c0b1090110b631183fb07ea402a149c02f0c460fec32481dd07820f9c1f282930bf21514250858d005e188c33f84830da609e422781e3085917e61fd8293005e0f940ee80b30a8b4bcc118926120a90a4e39981dd052608949189084885b219cb3792c50d610a4e1fd8405005e0f94311864909424052107d26d20dd077639a8fea80ab104420290b6809f42fc1ff90d8805f399430286070e6a1ccc2a2802f21fa5f1420c82311db100be2a286070c461ccc01795832fa500be2a286050c0e00bc118904a805f015478286690cce151473286050c0e19142fc87350e5a188c399841107fe21acac197d10f6240f4932805701be10b493a8ee71e5e3d447cc804f20c600bc18982930c3a083c3d981dc9e0b180430387350c46560cbe445458a8a3992776d5951f863f441108ebc9dcf412c83284c320b93b8e1d181d29ccb015432297c30572385a3f5d31b0d5504ce298947280ab5f0c32086450266015440f8e1c83df1e6ca4140558c0a3fec09986070e5a19140f787eb07fe106426180551e0a3b5c10f91771dc50156732805500ae41d410f90509ccb468411890509023162499347eb8e6a181c399862302664174be2821f2b0642120f7c6070c825f0c0f781330fd62044aaf83311c09204630386412f8607bc09987eb06620cf458c47eb9c76557c59483351bb504ce2a2872d0e6a181439986450c825f0c8508e1d0266397cabf90aa8a8b1cd432286050e664262099c7330c0a07bca0a872d0e6a181c18481332abe191432090a121220d9c18480ff0a8a2f6c6f3964d229a520a2a2c3ff08324254777805700f507be32097c303de365c3f587330e5a18142a291a30c8219140f78da30e6a1804850909108221064854909b1e6a3bbc06f8dad0b1a12122a2c64103de5f0c6cb87330e6a18146df85450fd655fc85045458c8207bcbe18d970a8a1fae1988d868a8b190432281ef2126368a0f7c7330e5a1cd432286070c82180430297c31dce387419b81ef1cbe1bd485541ef866e42ac8d184c1066e42847998eed2d86410c0f7916d0fd6204473287092f7e1514847c5992ee64e62732c4ef01fe399429c8597166a049c5ed940322393bb619b90a89ccb5eec7324ee78e661cb439a86410c021814be18ee7213e423c77650a781be09e2847c7350c0e181439986451e66188cbed86412f865f62799d09105ae412a776d7d923464284799908f1c5210642c695d11dda037c242509f8e661cd43228605066e42668508623213e4242849c6050e6a1cb484787330e6a42841ff8419214d3b9e399872d0e6a191432086052f86188c84c97dd1c761bd4bec90a107fe106484983f51dcd5f76399872d0e6a190430297c30c8a426431183372fb7428484fc3ff0832427a853c72d0e6a1914311909307ea3bb284fceef07ea425284cd7db1c760cdc8484f3588ce3bbc84d80df1e693cce853909f211e104420c846721323bb406f8f32afb71bd484783372fb30cb46ed4ee79dce130c77657d78b0e13a2beac0ff09dd5f4e82e821f21095b0e24495d108225b0a87ed0fd1df55efe73387231cc55ba61bc96e8a347160c2be84e8a2275efc889508b96a22d6c29e8b348f6300cc10f97d321161ec426191a3041d5f4e0ed821f05ae422abe8d7b920ee087c84a54678b32519abe7c2091fbd5f362c684e8a1fb412c11b909090d73f1485f90fd2f9a00cc261886b041d5f367e290fd05ae426abe5c055231d5f2685497c7a0c2087c84357c5a142417411b8f12ac630064b1857c38e6a0ecabe0c0b304f1449e1ce9126af7f441c26190ce875f0dd4bb883aeaf77161cbdd57bda2ea16dabddc4e90afe171abdcd05507fe412abdbc149071e0bba899c5870a8e44cabdac3452ba94946a0d92510d0548d6a41923503915a1e15e9686af6716641b3838b0b76208c412882d10ee44c43f193990e9e0ea438486eb06521d1abd8c3a10ec15ebe31283f0af5b158431f8440a73f4e5437a939eaf570dac0d9421780b6085a0e6c39703995ea61ca9468a97307f40ff800d0bb646c29efc85b0e3520262c793de8237046c404549584ae52e2955c587292912f61bb92aa858f0b1c25e451f80c2147aa35c39728d54f861b393e0a6c30dfc9b0427f80b209fabd3d7a71c3214fc58e57a78a86)))) (q (q (ReplayFast.packedGroup 6 0xfec03d85e9208e0d0c324905720f2037ca1684a124623cc41128fe49e633cc482a907ea0f30fec00a801d298601ec41085e1040617a41a1905707fa425c8d8822520f1415e2f4801d078242348d8822520e1411e1e08ff11e5a100480b4f2d87863ffa410c3c31ffe0fec2f485e11e5a411ca168820a08f0f0480b84011fe13cb61e08f2d208e405a796cf2d07f617843c18821803a17a41e183c120ae0ff4410821d236241c282bc5e9003a3f1410e91b120f13cb6a6190570da6037c13c90a720b23cb41348962a14f258c1338f3984ca3ce282bc3c1208e530c1fd85e90bc2192485c90a720ad411e2008235208d415e82b90ff2202099c35b8974a1735b0c85c840121d95b0e20383fd2181564e013801507820f1cac9813c926f05240a68936a16342c42068423083242caae8c5a90b0956be1ff840b1ded564e274858f026d53be2f0864888c716a423154c3a98653bc20683ff07823afaaa2c4171e0153bea6194ef07860f0420c8feca9df0f0c76054c387860f047f88fff08063b12a20c3c30782191c2b68079088d3b462cd838f1da150363238440a5d3052c7ae5261806623b27a7c39f03a9125e24b8f4f0b96159c50d514f8b12503224bc4971e9e286a24bc497146e125c2f785e109461a0c816866714d13d3e8a783c3201645041ff8a53203d17fe00e801500f500ce2ff83c107863fb401991db076e3fcc2058ff1081e3afc1fd801d002a01ec1e081a1047e3f822ffc0330bfe10048ed83b7204d17fe1e1900a876f0f0c805914f07f617a42f083b7003a005420183ff202a407c76682930e721cfc81990311fd617fc36d8783285a01ec911902f205a03740b88f8d1e9e012c18a8501000d476e8a08032a34f0f0c1e091a71fda101c7f951a787fa104c800514187860f047fd83fd20153d4620d95ae95275514a414a87af1a507a52dc1df03c21eda523c3751ea10f369c0944680670f345318033148e294e9309014948f286c521c4a50b952306375952888c70f0c1e39440879b00cc50d83cd1182118c8a783c1104a1e6c89894ef290648f4941944701fe023c375865d2c4e296a460d14f118220943cd9131247a119ca2348c18066286c1e6c5bb0b2a0f32231c03308c616ec2ca88c088c7453c50d83c1104a53bc2318a3c91830f0c1e385bd0b7614bc2cb85991486510452943cd87860f1c2cb859914be0f3453744638ac2530a1e6c555288100ce50d837308c600cc1e6852f0aaa159c2b68561150e230453c84ad2b8e042c4b8c79d100a13321e6c4630a5e0f34ac58970879b118c29783cd12e320942aa91da879b12241e0879b247a023c89894470cba120423183cd152511861ba83b0879b52142b688ac8067286c2318461091200cc4b883cd148e2094898944707821e6c91e808f0cba1204549c5611479291e29791db0a92296a4b8c4630912156c5498a3c879b29e4523858d234d00ce2308a1b08c614bc2448373035e17bc2f485e1004e00542f983c1098253bc41291410aaa15b48ed8139148e2304ae3810b0f4621d4a23865d258625c433483cd006608047b251dbaba216e28a0c56708c712241e183c10882191c2314a4587160ea2261c33d0751118e23184892d8629142618a938b12469a261c1af004e005497481390bde17841e086830986293453f88c708c2476a261c1af004e0054974813906e60f0454987a310ea52c451e88ad02163da42618f6e952748f40478a93290a564c4564a93ab2628f2522c4890bde17a42f08027003a00542f983c100462a4c46091410d0629142308667219d45062f785e90bc217cc1e0914114f252143d18875288e455c32e92c312e15b0e24483c1078601e4221559388c20f04ac984651fe9564e1e08f2288c712241e083c308865b0c23188250f3644c4a61958b247a511c047865d090228f4a429592ad8716541e383c32ba2148c2cc84890782110422180790e460774466833513dd57462cb8a5eab2b565453a853f00f222f2acac5310a7201e445b559380f222b2ac5c3730f3644c4abb923c88c712241e083c30882118c52d91410c8e55fe51b848f14d1530e3cd91312986520a231c5b909120f041e184430a7e01e4459446188c611842625545a2ba511aa77c79b2262520c2649282a5d30f041e3858725d213aca74c6eb01fe54a2974c3c1078e5f5a932c5a5229149862df85c12291469e1e283c1281a11fc32e916d811e1316aa294468987130c2629528a29f0f047fd5141878a0f041e3858d09d2574423f86eb0cba023cb1c50fd923a474c4e650df8b065742855c379264942a62d385c6a0130dc48a04f8b9f163e1427e90089f1713ec27c8f8aa14342847b484c31eed428626384c51ff1427e80b823f1fc942662478e4aa1271594277507b8916124473750758b0e1712354c64f0d521a0a832c373229e511a831ce551cb63784acb8c6aa0ab119c51b50518c8e53ba825c011001a05aa429c0dd0539214672d86911cb11e0e31092e8800b1bdc42888530ed61e0c002809a8a2f145c97a45fd8e4a148a24ac6290d610f3623085fd079a1252821c2671e593d461a091e89e6b123c333917c84770de40dc403185b200c2117c259047608bc7e04f33821657acae34f2f8d2220c278fc4a10cfe1b4a782c3710cd245f2732ce650c461922773c7dd0fc23b963cd9131100e) (q (ReplayFast.packedGroup 6 0x14e4bdb488d926e27840a5891489e713ccbaf8927116622f4897888c917b28044dc89d6911b474c9e58389139113ce1ce846107660e742318027003a0a940b387c5002a04dc2f4832923625ef44358579133e13cc44688bd113e22dc44c9707111113cebaf84f31352278448a89dd132214e40a5836b1e6513ce46a88f511c22374478853909e5267e1e083c7133e13aa4d4c9371352042415e96a5043a3d82bdec0150bc2080c2f4801d23621cd48ee53cba3a651b44f0447daf7a594a231c46308f90ede1e083b71ff54db62cb8f34a3cb0dfc9b64a5f873a4f2a231c5ff14be15b423191e50922286a8f2c5ff14d1297e2f785e9253247948eb446388c6297c297975f0b6e208c8968927296a275abe1c40f1de55efe3999462a8830f141e086c90d8a5cda3cad5c702161e522ffd4410bfd118e2ac8462a8835104a82c3c11ff6286c8a083b68bff54142ff4ee3adc63b8a2ffc027003a5f0c0b585ff1dc6249a2ffd7bf0bfd5f0e2ff85ad124e5efe52f88b32b2a0e24bcac53905dd565652f814b116529e61d08a78a7af472c1d453c1a66a2092511c4a700f203a2453d1752b8d1cb60898f8e8bff280439684a70bfe5e541ce87c5114e18741d9899f804e00541e083c706821cf439b81372f89229e39685ff073a1f1415284a72f2a4f5c51188a72782238c2cb8539068256544cf57958aca18749a389f28bff42e439684a70b6217fc9e0861d2a0a15baa77c3a305494f0625383b313e517fe39684a70b6217a42f0801d002a4f0430e846313e65e542ff8341040646c4b9c53c18e6e15bca3194ee8e5b28041ce82a5268e1cb49eb85e90bc2007400a93c1068246c410197bf0e7e3f52bdfc0150bc2080c2f4801d2362503403d97952e714f061d98a008e5b28049a38a0110122804013839d0f8a178400a83c1078e04dc10197bf2f864f041bb872d0e721cccbe2c4f10af221aa396c3c10e5a13babe1c3c10e761cfc27757bf8bd20074bddd1b123b91cb62f785e107820f1c27591810af21a2c3b1872d0dad538e3e2801500465a04a7157b9a25a52d2bafc59b124d13ce08684f2ab2b16dc8ba933aa7af5654baf8a0127ae23b49eb89d7073a0b2c013801d002a0a949a38a5f026e05ac459814d02123d72bc6c7350dad5d7ebaf8a00aee70534799575f901226a2acad595146d5b9e19a81ed2d870af4b52559594020e742458a1b091217bc2f096810d162602a06c3c30782129ca0654af8e061594a57536d815e1f9a267d65326da133a0c6c54100d60632ab1c3cb1ed1541615283a329df0f0c013801d078e16a439181650a59530e9bc8875069a5312a16c6f51eed4f5e1e283c10b2212849dbc0b108fd4536b84813d0371415e05894cea07715b423e4f8fa1423dba76bc64700f51eee3dd82dc94f31a841514a758786009c00e83c70aaa5d7a51ec3c1078e5b9a512c2331f1d287e1d1940493d316449eb49e5a076089c76b49cd80f206b24dfd14d036526e61b395709367119c7fd49a387364eda4c0c6470dad0ede1e1900b076e10048134951a2ea16f24a6ca3d021622b248ec395237523e676682211fbd11f623e90b890130dd41a093c088fb23e41b3908d0c3a0f141e083c712a226e44cf803308fa23744d988090b2e247441291310ea219744c089bf1e6a19a44d1894d0b2202ec242498192a21874a20899e92a32604846861d07820f1c512803308fa238c82b8951143e27164129131272926064e28367066e509415c8981288224f24c0c33705720d9c1d483872c9a50b44c0947113d1271647c908d0c3a0f041e387dd226249844e28a25137220249ca8a78938b49843f088070fba44c447c847d078e55ac375920f123a165c53a93951365247630e895107860f042dc85bb0912273422148f988fa00cc84683c1138a23e447a8597123a1f743f09131100e55ac2dc86eb0a6252bc478491d86ce24724e6d5952f2927161a189c50dd600542ba85e129dd27161b3956b10ea1f8c48ec91d066259324a8ca232f2a51ca48ec34308fa00cc846861d0bc200541e083c7139a279447089e11012165c4ee85310b722094898956b0dd6558a23ec3670066118c23e88e1123a50b419b82b3132251dc4a8491d8c3a27341e383c111c220244ee908d13ca1f6c3ee94c322624e544c8447d88c60d9c019861d0bc200541e083c7123a11f4517890310122a14198964d0fba44c4ab593950dd627141a19562923b0d9c019908d0c3a0f041e38a2511f22024a828a792c9a1f74898939513720d0c03c976e88fb0cc42cc838506ce18741e183c507820f1cb2694190fb61f8432e912d10ee201c9cc85bb0e12122429192110a5215e40a1847d223655fca20891caac715d4a77d4770401530e43b912d0786118c1a188e113de04942cc93992ac61c2448a85290286446aa16d64d07520e2c4f752e38b324e628f2c0d10d5546e68dc85b4a1734d1c50050a78b1649924bac7070e9525764ae8a4d0ce225d24aec6670cd22572846c5cb094a423283ec235043a41f284bc5a30a49423630e8a1aa0ff0e6c97150798732479282bc1272dcd41562f494ee909b01f43c5c84d0f16031a410c3c110420ffc20590ca90430f0c1e090b7082e439230ec82107860f0430e900aa08f162c2e34f31873e5012796c5790379208679685e1002a2084101801d2986) (ReplayFast.packedGroup 6 0x721dbc4630aaa0edc9309303281a17fa231c4630b6216bc8a443c58ab615e450d83c50bde17841db926126061a2c2ff84a70a9d17fe2f785e10d164eda2adc9c9055a26122a7c6470da10ede930849b0ab5009e8a083b680470d945224015802a280200ec027003a059c7c69595124d00569a3861d124e00544718a630c3a24bc4a185bb104621dc2ff80230a9e4e445374023802a238c531861d125e250c2dd8823225a008ca3588cd23a627ba2a7c877131a23742a74015802a238c531957f275a498230ec4bd004517fe00a8a688bd316649c8443f872a3cba00ad347002900ce0578274802b008c4718a63078a007400a8f1f078e01ec21f88b7003a17a4019918f10823c3221fc3c500460f1c4718a630bfe12f44a184890b76208c89688b3076e43f21e3c4a729e90f0e0a48ed08067008c1e285e907325472011c03311c6298c33583c3094212242ff8687004622649a388890a8616dc412913111ce473446c43c38066008c4718a630786118c48143c391c6298c01188fd11b219ac24485991e090f061b795c68047008c4718a630bfe19ac24493ad078221cc40386870b750f06011866b078a17bc2f0868b094e1b3c1d9861d1299008e9d688e30cd612ac4ae88e314c6118c2f785e10d0a4d1c3358489004e007401183c10a5e1554343889302d649fc4468f8880470f1c1bc93470cd6009c00e80150046036c11d813d06825d9c48583aa878325741e393470cd617a42f083c3004e007400a83c1087e111c06f823b040246c409e8341105510fe2f785e10d0a005421f92bd20c208cc78d43c7915a19ac2c7916f01be4eb41e083c712b227cc27494370e760eca4f9d3ad115a15844ac48ad8b1e17bc9d685e10d1645249a389f2912722b49f1889293e7238c53185ff078a0f0c013801d07665acc36781650e6a16bc39f85288c3b1cfc30e49a9872e51b247cc8f91f9d20ae4158231046a087483649998c8e1d224b1d19b2331256e1ce876092b319ac47184aa929b256c8e68a16926f06840ca8528925f238c4d4466b8cd64982343c59914dd19ae2ad88e314c61a1c45b8687078a17a42f0866b125e1b4c324492f8bde1784345466b8bde1784345866b0d0e0f141e183c121ae43dc85e90f1080224bca1f466b929a1a1c1e2865d0d9a24dc335494d8cba0f14369868720a919ae4ad8a170cd628a2343c5ef0bc2253434391a711c6298cabf894d8c8e24be1e286d492170e6c06b48ed8ef21d42471d08d0bd2178400e801507660d0439f82032f75238620384211de123763488984913f12b4086939e90431b5c39f83b28be7546407343c5878a125e24b8a62878b0f14410454fa78a242c3ad43c58a9e0f142f9889f116e258c2f485ef0bfe1ac4068839f129a1a3ca718a01071646ea44fc3c5113e22de51b848b1435227e4a685f30a9e1a3c4b1900f124d208680a85f38a9e17fc53785f309121a3cbb48a008be717cc1ba854f0bfe17bc2f493250d6117ce2f988212171226625388e28be717cc410c54f091217fc347976914dd17ce2a784890bfe1a3c2f988cd0b3220843ad8391113d208644c836d078221ec43f9131100e4e543a785b5116e1bac297959309dd17ce2a786c90be614bc410854f0d9212242ff868f11ba129c51748dd8b3220c42dd83491046209443b91310eae1d3c38496c08be700cc2f988dd11da26622f9c3c50a9e12242ff868f004e00542f988e1026e23b44fc8a130b324f8cb84895891db153c2ff88ec91e30e4441848e1891223c4470890291e312241e083c70b1e28f4278854b0dd64a2ca05836d26861d3a2f9c54f091217fc34785e1004e00542f98707027a27cc4788a072d6624ba4f9c10d285927764a8933a91db17bc2f490ab0d610f16476854f078a0f044ee94410b2227ccb9b847f21ea08d492f8fc493e727742a788ed0932153c2f485ef0bfe1ac4855854f0bfe1a3c4f983b7145d27ce418838b076e27ca4eec0330a9e17fc4ee88ed0d1e2386418839111c1275e77d92971e0d23b61e283c1091223b4b9b9260939303447a749638a5e41424a6c54f0bfe29ba476c8ed0a9e19fc32e85ff14de253443d91310ea20dc44b1494d8d1e4f14493493dadde4f12476c54f0cba19fc8ed88ed2d66253449e8750929b153c8ed88ed2d6617fc434887714de1a3c2cc875b0716280249ec36706e22562463c08f01cd153eadf854f1351156e1e283c113ad153e52984892b7e429c2ad854f11d9156e932914e8a9f27242b389c92b7e294c897854f0ad6429c1e183c1143612342ae894d2b7a3da41fe8f6a8a9f29342a78a290aba15ac46390a7078229fcade810b2ac5153e49e90a7004e00742b4855b0a9e56f44638a7f02ce2a3408592e8a25f56fc2d289c9004e00741d1912f03a549962f785e10d06162493253b792ba40b294bc4011e31469e4ae9010a25f15acb714a53ab7e27242318a5314c5403e1cb91ba950b0d548f449e186de09a40da49dd8066240a497ca852efa24ba4a1c5990b36250a4e4c5ef0bd2272435349d78b224eda4e4d08d1353118c53148d580f212aa279c0d12531118e27983a3054a13cc1d185ad08c6009c00e929689e70074231802702ca2354279499faf1644bca12499182963e3249bd1a707860f0448acfef1ffa100480748f586ca3cca46ac3c3078e16a4391852c917b))) (q (ReplayFast.packedGroup 6 0x191c21c89e5255e4c3c277904d11dd3b2e253807a91af079c0f488d706ea0d7246bc8d7076129c60098025033604da46bc379002600949a3813711ae3de24f3c66913cd24364af83b107660de41ba8ecb03ca078c538890c9d973b5c9a388d703c63b2a76bc6eb002600940f19347026e3b5c90589489daf078c4f24ecb84ce3f3a4f2c2671ec9243648689e49d73034414e47858f0a40da4afc1e303ca47744af85f10bc60794009801b043a08c41198ebb1fa23f641a28ed70d09257e0f181e523ba17c42f1801300363f047e582270d0a3ae4323934700f524ae0f381e906ee0d7248fc4ad099d24367ee82211d9523ee01088fb0bd6178c0f28013003600940f1939d00f624342c5928b027a15749b58649045d22a639f822e804327f447d85f10bc6004c01285f503c624342c589a500421c1c09e81bd06fe27a4345891f125622a4338888f021a259a454c8a9021a28e2495cfcb05b640a248fcf731eee1bd494b867112cd0086486855d0be2178c9b4936b0d0a0084a54895e80431574486858b26f626941b388fb11862a5c01083391166509454487db0b465bc2477c10911dd243601288fb002604dc7bc89a511d2042445740218b16004c01288fb209e157409e81bd06fe15448898021203a2432010c58b0bea009425f85f1004227a448f85a72609247e495891f126619c49f55113920a40762d3901ca09f413c9b58a64a09f4da415b895ea03b162c99380250bea4c5c2e385c9097e40727ebc5f10bd63f5a771c01b004a169c7714fd78ec64e5c3af4a718e7608ba12cc589209d08be11782591fae08847e449d98656507247dc8fb13b20d144fe49d9a7aa17ac2f181e503c6276403c8649105527669ea85eb0bc607940f1822d0c9212949d348fb93b2248c2b593d52636169c2f885eb0bc6004c2fa85cb2396411c95584a50d561a0c1f2870711f6295c889866713421bd488986b7222923ee4dd88fb13ce29ec524c2bd065659424ecc9d906ce4f54a128337057226ea519d4b72c5527663ee91310fb644b41b3856b27aa27644c789bb296a52c44d789a10b464a9a4ecc7dd0f362764898836703c65b7a4ecd3d50fba44c49ca89d911d20d9c9b49475149252c45194a4992e6473452449d98fba44c43ed912d06ce23bc53d89d90b1652c4a5a8a3914e2127c9e9541dadee593aa09c71524f550361c4838b127d4f2e29a9772a76f0e2c89d539787421aaa89dd3952276125a846c5870aba170a826c10b021a236a80ec5f1004216fc9cb4f8b8b3e052c84647fd86765772280cf8b1ffe40742808f8689bb13743fe904ca73b159c52153938b525a129c7c55126d54dde009802503d2078c18283030e0604e2987c6691375235e4a4888f0212235a95bc59b0b423a52957c66911854a8e13482651f954a5e4d086f514713f0e7e1821d1fa149ee15e96aaa4cf0cac9bb52658c4a499a930cb49091e2ce290ec59b1e6927e615189f905393bc6ad78ef0a3f70a8cb0280d2a3d757aca4151e7a88a07228edd4af234a557a8b7c017001a45ba8e5c5a71e5d469e1c583871c2613cc69a519982965e528c3c39f01a2073a8c2c7210d4a5ec28b7c5a7147a03340e84015819200528a7c1d52b4e2802394c4bb02c2149a393c7290e4e17da8a4c53928e545162cc877927292236127829d0fce223413a51418b4a21aa89ad64b0fb526fe1b289bf004544be3cd91312cf107be07f81eea1fb13b4a1c84e8a1af44b488d50bd8b521d7a85cc38b214f0d84b4750998b4e47ec00a81d2a11b0e24af681c8a0f7162c993506d8f3644c4a4191450e9d41561c59468a0a3162c9bd44cf8226133a81dc14b2b6d01de137827106b901c603b807100513f16041803d00293e260ea878f86a206fa36fc05d07e5138e327862b0bed0b0636f84e30e0d03c6078830f05821e3c0aa4f6990f621fc3cd87ab03962076a41881d24793d3e2d1927c9e5f162424f85c890674c5c2ae8832802b005489a4e51802a5cba6d2c0152eb92a3600a94ea94ff0054aa34a75802a5bea537c0152a0d29a600a971e94c70054a694a53802a548a526c0152c7528f600a927a946f0054b5e4a2f802a5afa514c0152995286e00a965681a700540694a17802a5402509c015255d281e00a95148dc300543704a01802a523a433c01510cd27e600a91e693e700549ce49ef802a52824c6c0152825261600a918492bb0054a0e4959802a461a4a6c015271d250e00a939284ff005413f492f802a47aa2fbc0150bed00a600a8028924f16a4391875e91db1664476490b895a4e7a481c331283123f601d83e291cf21cc3be933a91c70cacb2648dd8666588246cc03700a603cc0b59215027923365ee8da52d22398245bce911ac61a44747485190a2352a459c339133d22b6259854709d1011e0239253258a4ada42ec85d1f89226600a80a12e55212600a80a91091224e7c08ebd02e63d9a335d73d0cd5223600a860d23cd2226008921c908341ec84c8e508d0f115c24590991cb119ae71c8e3f0a6a2c9a30ec61d1d8e089c7eb461d848208a475d4015802a40eca8245ff89fe1f522f7d47b2396008a2f0d2a31049156e068839f2305125e1b083390751118e1cf930e878b4fec14691ba876f12448dc9390804f16ac4e44015804e005424b401d8b4a1d7a00ac015078a286c1db857914ea) (q (ReplayFast.packedGroup 6 0x25dc1b387eb0662253a3f5cf7328491aaea44944a8beb166479a45f1857a5b622f5cfdb130e3d322f1c1530a62471a2e1c32b057a5b32178c1e503ce0bc2264c3991255128e36382a085ff14c4177401380262652179c10923d50bc61d089ce83d3042419d930c80430dcc19883a880371e6c41291488027004c00d88e9136e263c198838506ca3ae4b26906525821bac3ee87e10cba023c3cd8807223a03fc01089a10b1a589c1e9912f133626bc012c53728e500861b281e3150e50744a440138bc617d438389a5004a004c09f81e32415006e17f855111d207a41d3802100361fac9bb837b06a20bfc0f182a5056625dc19e88ee83d31fac457401b89461fac17f88e9074e008419483650026009400d813903d21bac1798eb9070645420f4c3a7004207a40f1830b06a20a941d382f10041006e1d380210b460d9400d858709661c0caec912f0a4e03fc8c687dd137e53bcb2689ea89471fac17f88e9074e0084391873105e30ca42d183650bc6004c01282f128fe128c1f481390d56170c1c589bf1d7217ac26484c7218d17ae51c8a8712cd170e5278a8712ed0bc619485c305e20ae454b42f186520e2c4b5802314ee0dec17887dd226644c453d915712cd170e464896b06f6223a251c5f10bd6178c2fa8587115a170c2518e508fd70bfc1d380210686154c474936b074e00842d187eb074e24fc1a8837b11291fae3918fd68e5f0dec49f46ab83d2078c92c42ff85fe169447483a7002600940f481e300421fac44d89330ec61c24355872f06521cc498b813906160dec4f18365111e230c15b89c112091cbe012801b05fe16943f5816f0d560e9c010872f10a5230e49d8a89207629ea447c88f056e230a429c013004a4c5c09c9207115d1aae17f85a511d21fac44d89330eca0e9c010872f004a006c0b783430be217ac0f281e70b9606ac42986aa92670e9c010835112660d0c49f493386a20e9c01085a5002600940f481e326ee24cc398830b262e04e2499c5a51fad1cbe2d2856b0e5e5c04499472f802600940f1856b0e5d226e17f83a711360082397c55d02721cba499d377002600940f481e30aba1cf4a29489ba7aa1694009802503d2078c98b936b02721cbc3b1835106161cf4181472f8e6e1cbc18447eb85fe1fac9ea8ee28fd70bfc2f591d70be21faa17fc3a70042226c19482ff26ee0dec19e82b3111d22560f281e7112a5a6414f42ff94d623a444d832905fe0e9c01081e3127e0dec4cf86eb061203fca4187990f4621dc43a944727aa22544f3931b262624ca4cfc3a7004224fc1bd928310e61df491e93d50be2178c0f18685112a4c6c951890485ff15ac19483a7004217ac00d80250bea070c395816f034e0ca449f82ff0e8924fe0f481e3060a53a4181489b91d2226c1d38021068615ac2f585f50e563fa47f283a70042006c0f188ef151e13e48bf8fe291df0e2c1b28fca91370e9c01088e911360dec1d38021127e25ac46488ef151d25ae1c58fd891df169c4f5814d12d64c348f5806b0a6a28ac4778a8092d707a40f1896a927f07a40f1940d1fb22a3c4f588c9127e05342cf923512d703fc085830b0e062a0244dc025003605ac474836512d64074a068fdd07521f6c43b93131136267c488501d8b4e0e9c01088e92636074c7ab83511fb23f7615989769fb30d940f481e31d7253f44df496b856625aa7e5ceb9269626fa7dbc4a924b93e4e2d293d89ee71f6c896887714e1279e4f3894e9e571e6c99d4f21a5463cac13482671e413d8e89d834d2d2d3d5615e96969daf166c8e94eb9aba60ea253bc3652b965722538d44b2c2a4f1252bc59b07524b043ed87e1011e44b440381cb0b7602fc506c48901c9278e1c483851221273e350829e8b87168c2a385c2938350943ee879b2b92295a4c5c1e503ce0e7c75c498990ee260e2cc875a92f71cdca3142db9ec63edc16d8f9292731974a0c4923a7fa120a46bc53f0b71225e1b88f34912b22544a28983056e262244ac89512aa0ac44b9489585520aac50641d9a65a076446b8399073a0e6c1c18895112e25dc4a48905128a0db415e85a10e9e21a445fc8770f9e0a1c3ad489786e222540ec88d707320a9c4bd82bd03da0cb48b297a2912b235c1cc894f054e25fa0ecc8bf11ae0e641ce83831246166c0ec89c112ee27ac4c5836d04920af43db87a7268e474c46441d99246235c0ec9347073225fc1cd801b004a059444a888382923e320ecc8bf1246166c46b839b0706076400d802512721d649e293910db618643478693112e1bcc9a38165139e226c441881523325d424e7c36d057a07940f1828b050e40f47d287d7029221d444782670ea126ee146898785163d5244bc923117e263c4dd9347078e225c4cd896f8a865eda49cc92310fe1eac49c8ed7131d24e643d91310f3624e44a791cd268e273c44d93ad2676237a49cc87f0f5621ec46b8383057a5ad4538492391ae0e6c49148bf91f6235c1cc839b070625bc49c89e3130e26dc37a8a7704920af41b687cf0f325ad43e48f7311ee0bb445f8149065e3f06104831c9ee74cec9a388be8f431e8498f4ed7a68e55e444b4a71aaf24d1c447495f8d1e1b4a486c49929b523be252913691af07940f1895f121a0ecc46b915106ea0de49a388ef13cb1cec8ee48ef83ca078c8ee801b002601ec53881e30e7e) (ReplayFast.packedGroup 6 0x3f648b788590b124e948a589249fb3472c42cd16f04b211a49ce8a1511ca216449085a7211a28668638a3a90b30964234885911c91a168b7852f24264e7434248598b420efc1de87d510b21e64ae442599162162c9ce825922de4e94342ca190a7629722e2ca150a76290212cc58b08d245bc9d291910aba4dac9438fd90b1645bc2e2857f26d24e741dd80b104b2506c34285e507e23ffa8c8c58b22de4e942349191238a3f665208fd9124147162c5916f273a02c44f493ed1e5d464681f916f88d2127c51a516d8f5a454627e9486a29f4264541514b9fb2297289dc3f107e6176c00683e4a05340a42a0853b14e540a645a8533117521661b383bd077e1f4c439874f07161f443d387e10baa173ca3684972052216437b51378a763f62899c32924f144563f1802289971bd4265499fa4221494392921a88d3267c234936b14cd140e7db8502a2270e8c91788ff29c2470a4cfc55d0aa2115c9ce83b90776402c4cf8ffaa1974e7450c507787720ef483b4fd98b3e3f648e2978a88d34e741dc83bd0cce0d9ca5888710fee432c234499f933e0f8a865c48d1431431e2a09098a0ef0d9c3339076a1330ee41df8971821625c4ae4507d8f36546283bd38129613df61e98f7d0dd652cc8d1865d22da4752282cfb7101a1412828d1cd0ce2413e43887f708d9413637587510cba52ca24ec589093940fe2d3858b0b9140f682888ea8a170efc1dd87150a151eb61df83bd0aee1eb40e4503b8f521dec7ec503780f20692814c3890baa174443d87a70fba521c0e492472849407603c81a89fd3199ca234fdd877e0ef43e993e110fe1adc3ad4fd9877e0eec0a585049faf16ac9ac4785a0fa1e127e5c0d303ad3f167e290cb080643927e2c41b081e42da355d12d10ee1aaa7dbc3bd077e1f427c7c37322f93df62c69529250603fc439958920a53dee323849908953dce29f9395273e21cc2b8880711ad3d461b394c72ad53d3e42492a101193d3608b884888eb11d48204f2d8b163eda4a8d4850a7e2542774d04b257d3b4e12a808c843f087c7748221207d087e10f822b1da508de81b823720d53b8e021966e9b3f0af49d44bd781a20a825d3c71520a9278e4f18ba7154e044c5984ba7821204345eb4aff865a0cec58649e3974e2bfc0858d9e8ca3182432885f68027004c4f149cf8026273a00ac013002939460098fc49b4b004c8b74071802601c2271c01309c51c9e0098726952f004c84c4a8f8026453a424c01310912266009889891bf004c46f4a75802629d2531c01314c5294e0098a52949b004c5264a3d802628f251bc013146d28be0098a2e9453004c5144a1b8026286a069c01301a51b8600986e09403004c50048678026219a4f9c01313e527be00989ee931b004c4c64985802626124aec01312b925660098958929b004c4a6427f802609fa2fbc0130bed00a60098028951301dc1004a818cba54fa53dc1b903760d444fec57903a507667bd82351ef9004e4fe81d904b6004a4fec9fd0566004a535c72329a1299624d80ea949f0e945374223a1ca088c83b4a3986fa5172515d1312011281e2d1855128fd27ae347936e93cf4d0c9ca449d8b4e12742e449e3949a273a4eccecd044e3f7a4e7c58f12b257624e0d177232126de36a864f0dad26be0fa8a7e8ed303b402587688ee3012c03e8770934b3cb40e949a38ada06b24d0c1a124dd063619a818c933f00341f9446f8ce211ba4cdc08508e2470a4cac74505261d2a3c7c1d1039e15e43c7498f807249ba00dc01b2675262e1c585992d35261eb21848092ff0e2424b45758aea4b747c749778f4e44b4898882312e75b1436085ba92d70d943ed87dd225a1e6c88d81770365259e250854492ab51dc9b0490d8b1a2432459c361116521063438840929f0dd44d14949881a56ba4a2c4131ea124fe19796869277151c7a747298b561ca20e6c5a1039924ce1ac8a069257181cb3549118cf25322482c3732cf123fead3914a91f71634a4048f786d65952477c37f2da923a6820977a91bf0df46d248db86ae5d92468c32f2c7d23261b993ce918715949be48af8b5a5442456d32f2e85223e1a19348910b0e3cabd48538fb6125a397c39d05490056916801525310bc625b84ea85ab093ca5d41e7aabe494ca5741e5a7ae16e20f1c0b32aad004e429801306ee079c0f18275015e07941bb934706824dda0f2c1e703c60ddc13a808f2eae197426288db06da1d44434912d268e23ec44284bd11ee237c76b88d080270bc442981e703c60b54bab8279224a0d7c1bf89fd0026023c474872f070e4b0404781e503c648f43cc87a310ea4a0c16782d711591cbe47481e30e5d0b56178885313fa19740f381e3006623a416a84c5011e09d41bd872f00250b560f381e300660b52397c88f12fd0b561c388e906ca19740f281e3288e4194434887306521df4397948300260b3416a88ad8f9e0a0c81e44c986525312178c2f113fa1324429489baa5a1f72178c2f110a522561d0835c911f0d944ec42f183ce078c01982f106ca23a2178c1e303ce00cc4c582b9111e234449d82f1281a5bdc3ee80211221223e0f181e700660ae444782f114c9223e44781e3112a23fca1296f70fb900ce1bf8032912b0cc44f5488f83ca078c3f58225046240f2429c1e503b2255415c82ad12e625144c582f1120a))))) (q (q (q (ReplayFast.packedGroup 6 0x241df83bd110e16cc3ea400991e601c40048a5122420acc4bc400991e601c429783bf077a002451d912112d21f4453985970a6e28749c2836707725b143a790090cba1bac53e84990c8e3fec366874107aa1a6443347d186ce14bc1df83bd143e24b42cd87d10faa1f7443487232e6a1d3c194965c801323cc03885310012290489082b312d9002647980710a6217542e88a1f0e4640cc38c886124ae00242cd892480130d9c0b883bf077a000c4908f97121e4e149ca40038012000c1df83bd07121f543d687db02aa0c541d4407192c201c450f89970b361cbc48b49978b520ee41df83bd0e5e28144fb85911f2e265c3ea87230dea200426880ff2e0206f2038c9610a5e29445088a830b225b248b8853d25160294516811700e20d149ee802892c3275452f8a910a622a0a479c2ed11e651d44fb48f3a23e0d7c093852f077e0ef4479859b07121eb43ea81430fb63bac0d348f3898251d4865452b8a1616642958a5d0a6229ec8278fdd2196166452e8fdd209e25849f2808f11e6241a4b0ca5d0a622962483d18b223e4f944b08906a19728ec49090c7a23e4f944b0c35306a202a404e8960a09f14e44584a7b94ba14e42988537209e166452e8fdd0a7202c453d4fdd877e0ef49948fdca09f51741a880b10b9222d445285c5093658cc8ea45c993d202c42c885c894f729ec9f2888aa07b03fc37a84d08b935b2408b85c89fbb0e5c8b64a7b926a14c449649d5941214c4502452b8a5616641df83bd13aa447ca98835f0dd64e143a749d58a56142c52c88e513a927c61958f5093ab14f42978913268e16641df83bd0faa1f44434887b272a265c487899d07163f74ab592e3209e26f4375870906525422489c12520d24efc424815f00da0692472ca7b280e048c08b88d28a57142c29788b10a8614fc52c85990a560e5c3d6814913a914ae295839112263f5c4e5452b91ca14ac49248e58b320efc1de903d265e23947eb899d092e27c27ebc5ab265e12cc2c78fd72bb206f427581bb0dfe0d441ed82c103a602144c64fd78b5612cc08f81312132505c4c6802907da3f5a84cc5ab0966163c0e88f8924d22632472c90f092e245a443c67111c9142e443850b0a0541de1bf935294f70574a02940714f60d5c1a880cd037a5c44424450b8b32142a828d1bd0e35413e2d083bf077a5cd481ec7d10fb940a62d484b307462634a6881d72da214b42a492ea910f221c8148a6ca077123c83b50298a062974391946313fa2492295c5ab0a5528d625d8161023a490a50cc69d124d27f62cd850a934f0ee41de904f2d89258608d88d3123728f40e7478f91a61e3a479c3b9077a4142406c3b9077a255c40689f68b9306fc1a888d3039e3e240ad85c91479234e06680c90051034e1cf80d3039d221e28185970a152036338846c9007294498989d08fe716b429547ef8b8a4a62342c959249d17262c08f4e8b8b0334342452b86f20e6c54743f780ae0fdc295450b877e0ef49594509873627f49454505a8c60eec91783f92015140e12c8a60884b08241914259884a29b412c9141073a14142818737275d140e28188ea8a0b40f4281d03b084a140c284850b0b3e14140a989ec8a17167c12c89612281142612c9029273a14cc29a8a2d114a4f444ce97071395140e12c9029273a142448d85030a6a4d1c4524509a05214cc4928503884a29b412c9029077617e40a183b9077e45043848509101a200c266810b022622c49e889a6884b0964814903b0b3a109428585331432140c0a187150bf2244a285c59d1f6e203412c939d123617e40a1850b1395109681d859d1f6e1e9c9ce8425296a272a212c397207616748148fb70f4e51b486388010fde171412c83b9077e0eec299842514321334033814302a603fc44e83450345171624485c524ba29b424485c5207617242d385950b9614bc12c902907720efc9d387f3110e4a2c07f84cd218e2002443c8d32132221a3f9d02907720efc1de87f30a06201438a84cd021622722e2c4890b9614bc2e288f292c31c2428148f38b1228d42c58259205223ac536839d2dc20ec44b083752772269a2e2c58b09121714479859d14b923ce12c90290b8a0ee41df83bd0fe6201426690cb028617e489b88f311a64e9c0a58886a26f40a41df83b9077a1fcc40284cd021644dc2818715274e227289bc5c5274e22ea865d0290b8a286447993a7021622ea863c3bf077a16743ea5029a05229649988a6ca133052c2824503877e0eec281503b8b8a2972814c259268e09642e2939d213229cc50e88b52052167481d892d0bf2050c282503b8b3a0e5c81d946ca1334c5c2d389250b8a0efc1de85a10fa21e9c1cb88b128da29727ecc49f23dd28662ce85048b8b15442e2425984b227fa2e2c3b9273a171422b90cb203e3fec98891b507c6409c01d84231d9917162d185c50b8d285694f9482920305dca4148e587720ef49c091cc915f2484a4d88aa8a0b0efc1dd850490b34a6497588ae8d0b03244ac89e888d3261401483df09d5096623482588b8b162451a44698ad645bc2e5425984b222c4342939d0b8a11a42c4849f274a49745488a2d226e2502234c469273a285452888e50b4a4c5c50c45c588d24e742d3885914a22394a7793170b8a426451d48598b4e162424f91ef24ba4234297914f12011a1642c85890d0a) (q (ReplayFast.packedGroup 6 0x21cc4129283076a2962000c5030b36000c1df83bd0fa621cc236939b000116ce88d8143272511b6281859b08d9000600183730002000c1de83bf0a06166c3e9887326b9000600185030b360ef41df85770f4606d4047852f2eee3edc41285bb09121f4c43984c1235e511c00185030b360ef41df85770f4606d47db88250b76119400089f70b660e3c4e845b38006140c2cd83bd077e15dc3d181b30a5e1eb40a1817711560d140d3400180060ef41df85030b361f4c43992831f6e20942dd85770f4606d423281b30fc6175c2ea80010ba2173c2e983890b660ea2309c563203911b607f846c8a57000c1de83bf0a0616643e98873288e140c2cc8003077e0ef43e9887327361b743098639068a000c28183bf077a1664959852f0fa621cc29587a32822209435a87932f6a26543b18a1c8d6b140c2cc8003077e0ef4a0888250b761f4c439852b0f4621ec35a875b06920e4494183b513b51e4e00183bd077e140c2cc87d310e614ac3d19411104a29f43b1c3731db91b76309863902e2140c2cc8003077e0ef4a0888250b761224959852f0fa621cc29587a310f61d5436e81b3036a03fc04792830ea255dc375865d2eee1d8c8d788af100629023b1c003077a0efc28185990dba184c31c83450a561e8c0d980ff28224acc29787a714651b761b980028c7322c428183bf077a166495985430a7e18e41c889cb13b6000c281852b0f460d240da808f036603fc2cc83bf077a504441285bb09124acc297965f0006140c29587a3069206d41c88599077e0ef4a0888250b761f4c439957713a118e62818003077e0ef42cc92b30a86504441285bb0fa621cc43d875b0c721b743c98a268dbb18e436e83bf077a140c001941110f616643ad92b30a7e14ac3d1933b104a45242dd87d310e61d8c3c9c6b5288d1d8e54589bd149629f438cc7032bfd18e61df83bd0a06000ca08887b0b321d6438487d310e618e236ec3bf077a140c001941110f616643ac87090fa621cc36e8639a73618e236ec5030b320efc1de9411104a525c53346398a06000c1df83bd0b324acc2a1852b0f464cec309852f0e8a1d041a086471339184e4ff85030b32000c1df83bd282220942dd87d310e614ac3d187dd0bae175400085d10b9e174c1b2838b07524474bac92830ea255dc1da85b385b2278400245758c861b5a295c503077e0ef42cc85768a1745fc1fc805d08f113462b28343295e557c38186130e8a575443391db0d322444929447f8e4a1c7c2fb446d80060efc1de8a1488d70d940a9859f23cd10a61bf80af03810eee24d965e877316ac4c681d684b3226c24b400384b2000c53042ed8c8e1d2451b91d083b70f4c7bd4003800623aa05bc0a5016e00a2004c3d30936468c23f40038a1614ac00481db00060bb429f853915061cbc53942ed919622d439785311175000e0ed85d50ba20bb446588a3116a0d9c29888bb0e4653bc445859b20661c643c9800285db14fc29c8a83140a29cc39182ed28c624b2176c3bf077a166c1c487d50f5a1f6c0be973483b714bc0ed83b90a8614e41768a6d0e5e24d42cd8fb713be1e9c8e943b991961cbc45d96b30b2e3edc445889d0f4e52d2176c7f305d9076e29783b903b611ac46588a30b5a0e8c1dd8a8f11760dfc29b8891114a10a415b88c488d714bc1dc85430a720bb42d683a3151e0dfc1dd8a09144225b415b8a8b08531b841ec8ffa877716b47eb87230966216429142ed945a3f5c54841dba65e0efc1de81db1282232c50889c30b360e243ea885283b74cbc0ed83bf077a0eec2cd87d51f6e1f6c3d382ed117652d444e43bb911614e449a42ed8a7228244bf89b083b74e4c0a189ff124a0e242cd87ac80e30d9ca61956a802b0e8c00a400980e2142c2958009265e2962004c00908ae0ee40ed86eb05da2a0c7fd84e708d50bb622b83b9077a462c17693e5011e0eec21488710fee11b43388906885355ac9d5895687770efc1de859b0fe21f4c3fb88732ad620320edc00908ae14bc1df83bd03b6462c176812727ca54c4277808f24020eec504880d0b2e1f543fa43bb934e19c4905894a83b7115c1dc83bb13563fec80592dd24161dbc215917711f101c6285852b0012115c260853d00e225840ed84d10852284451689c329365ed41b68941243a2a62268c4c1024a428496e83430611076e285852b098201c44b0852f03b610a4508949b068a25040d3859b028627b41c787ac8853297c4ff41db8dd60ee41df83bd01fe04942688801100a1f54437859b272a243c50f89c280e3142c298853d0a56002422b852f077240ec03881db01fe049421489b1133a26f439186471ff6139c3a0442987720efc37a9395084f478c26841db8a1614ac038800920760d9c29e84c108ae0ee40ed886910e21fdc213846b1ff210a496e82351f9911ae2ba860f08d60fa436e8041037206ec1a885790ec515d61dc8ffa88d7183c1f4973b0e0d10a61dc83bb200e3fe42149024884f14f41dc83bf07760ef437586f5098e42847b587d50b6611ac7b6808f084e4efc4ce41db8982115c00085d10b9e0eec8e6874f272a1bac26390a11ed64b747b281db0f5e20ec31c8f71085310a48da407186ce130400484570a5e01c43a793950dd6131c4e18125068615d2038c3b9077e21a4437880500e225e41bf80af277e06e481e89c280e3) (ReplayFast.packedGroup 6 0x4d744905213ab76484a93cc6911239403e348900ea4d745e49354277a34a524413b505f848208cc82f5171a9fe02ec8b85269842a4dcc31386ce9bd3474c6f44239847209d292cc6012cc548ae2bc922aa4af5a241015247ab2245e4224524386b603f4497522d968231f4bdb8df4a43b4b74bc2449584f61b441298494a42755d41dc52118d1e4ac2903c251011947ee01d803709d547be029805726b1451613d916f0d0526ee4dd9144a3d72c645a8916916113b7e558853f17ed17f6b38827a846f15ec2bc85fc843f3b7c10f823682f305e475651e3849e0ddc9b3916a82db05b47568ebd03063b127c8c5db1f2147462ef91c78bce192276ec7a7225a1e6c89888231db9471629f8e5ea37b05640d450f7a1e643c435c90f6a1e71adc35f90f2a2cb1b544db86b0937716f4411912d1376166c8e98d1714a234ba4ddd165185125d64dd883090bf217c4ba514595e22b948a28af89db33b64789519195e214f45754edf843e3b7a8b8c275268245be13d860d04e945b621f8c84814700a4051808ca2cb30745288ab6a29f474c696514b89725a84aa085f688fb14f423e5137a2ca5ac2894c2bd0212586a779c423082e3bca827ca4d209d44563cb95cca00f401c8134ee586e63b92881cbcf1c76521459450cb8af615e439285fd0e820fac1f791a09dcb21ec772887ea15f235c8ba9484a1431b54369863b13e542164749778a0eb1c04320874aa0a707dc32194ec91d30f8430788e894771c1451d50518966148c0309224a09f152c39187410c8e4072826c38b070a315a81eca8b29cd40ee1c28dfea0530e141c38d2ca04b57fca749612a03b152c25985a90e464e4c85e91430a45401e200900a8a4f149c291815f24e929062a5872514813fe631d86c929f53f7628982789f9b14f45a14fcb9a520cac68d499f82ba16ac4cf4fc5904a20b43f189789f6f0d9c1d44f7b98da14fc55f4f7387b6111a51bc03b008a0692053ca37014e00a244ac24f112908b68d2860504593dae2cd97169ed30d1c3a34f658caa022604484549eab166c63a4eeb8716208ca9c882c849b0a4403f824c969b0dfc1ae9541049e1ac254cc38b06ce5ecc2448762951f2a3c9fb4a918af64b22547d3752a612a2e34086790bed28de51b802895070e2c24b4a7d88a2256253dd0850452440a181c30b0e620c0a17cc74105f21d22539d3f3128a5f0c8574a6d87160e54bd24a67925e02320fcc1f904f118fe31f86450bed29862a1853f1cc1297e1cf8fca94bb12e42934a5986660ce46c44a1d943a36e2528c10d1ee5292e29e85bc93af3f144eb4a418966293423f8a3b87ba5f3251bc92f10c928ce3488e6e945b15f40464a27a3264bac8b149fd89721ba2471c36111c502d60af89fc8147028c05a400790ee521c896911b2ad65b14b9a86db0bf651f40034a219c464e546c6494b8c325b14ab589b90cc21bb44a54a1d9bfe27547454a15867214fc0f24a11904a44c49ca8e2c8aaf155caa64a0986561bd47a84a058966163446149ff8d4246da4fec159005127de1f6844293db056408b81a693bf15c49cf49db8bd22d224eac32f1ea9274600c800d0279272e433869d12b5270e31082a0937b2d644d8c53f1d3926ae5ab853f1d35269e4f786d2934b03e414e499d90ce5ec24ccc1491bdd02d605a80288f230d941b08bac82ab05543c8800a932f1c74514450b896e142a371c6e301f612fa4bfc05f113525e61b3965b284925b6412882d2cb644524b4c157022e26924b0c36b0369255e3a289951cca1d2a423c65d2a95210e2af9074902f21dc2fd92e30eb61b6c30c864b0d2e210c42387ed102e077c49885d30e35252e828869692830dfcb7249358912120a3bac7750bb124b62dd9173239924962b18f7c92431e6c89449178b363202126c24d0ffd211634b88450ffd243e1c583851c1921562fd86f78dee215440a490781fa00a247cc6db10771c6c40b88148ed30e2441d400180021da23b8c0010ee123ce0008f68903b000440e48f18002529a005c0010015001e00080068fff00043ff45d9800217623f6c0010fd9205600088148ed700043b5477580021dd23b6c0010ed923ae1998df891970e241c38c2a918b1b5431d94fa9177474c6fc48b58dea5ac205cc39f0cfe0dec12794a3258a53c405c89ef227e47ea458c38f0292042c91a48af82f63e323a6d1310dd61d32455d2df0ede20da452c3d30ac23dea451cb330a7a2d3244ec38d24f5226e89f816a91230e1c853488b8d1e23c2443c36d1e6921862b08f7c90b333f40f68db290a70ccca72483b870a3142406d04d0e9d200e7be8e1a9003456c41247f78cfe47423fad3c90426017c93f47f38ad64dea3f8c8772acd1f4605f90788f5f1e9c3d487b70f965aea3d6c95d0dad1e4e1a1953481f303e4393476391da2a048dd472780be05aa36ec52f1ef91ad67c786398d6e5da22ebc04b018217563cd913100020dcca4181b5296203b401692ce8ba70e5c896887706321f3a2e8c9990c8e1b5c42f86d50c5227ca2e7c6eb0e8d15de3cc88690a572784a23450b823e5842282d3c1292d140e2c6889907be414a236c62f0a150efe3939028877b12e42fb40018a56000453641fb83f654ca001c799104621a491e95770b75000628289250a0627f4281859b00060efc1de800106e615dc3e98fb70f46))) (q (ReplayFast.packedGroup 6 0xd9c1588e6f146239c446e8dea892b15543fd814709261dd42448a010b66191c5188a9906ce1d8c4608ae52bce125446e8b4d0672360a5a6c3670712166c244885a892b0d9c1c4859b1ad236e4154833904b2340c8f3865d015e0dfc0a184950da209ec294835b06b20fac5a64ae586ce2fc446e8bb895330d9c3b1853f1d1623746fb476387125edc3b18dfe9463191c2aa85a90e461d7c3a0874914321a6494f83468b67123c1b385b31d2e23746fe45b386ce0e242cd848f0b662fbc3f693932bce050c6db833923cd16ce2cd848f2b1642bc3d385b31d1128062aa848f0912309c642838706ce191c5188c870b321d8c29f8c7f15022dbcaf38a0118752a06244848f190a1d8c29f8c7f06ce562c85c887b0fba30ec97183a90e120ca48d64a318e461d043a486eb06523d4462648c186ce562c4b594250f4e05f488d47fb828e124c3ba848924c22bbc56182a90b360d9c56c85550c8e1fec5a5948b2d8a55ac32e86eb0da21a3c9e2960710f60ca4ac58747155202bc1bf84948ff71c8c3a087490dd60ca47a88b108fdb32146fe8e890edb14fcbdb44938eda051c3ba83fb29de23046aa8b39146239c41b382b10b32124c3fd8deb066626e47a8960728321f6c2fd86950d2621dc3f6870d25c523061c3838b1abd1ea61b281e48edb1dd42478147091215543b68a2d1fae40a43d488c129de191c50e859906ce1d8c29f8db114030ce454082588ec70d9c3b148c19bfa36dc4ea8e888f532804577476d891e122438d876d29de191c7ab87a917e20d9c2cc8bb90666216e54094188f53123c3b694ef1eae191c2aa83652b1621ec3ee89b907520ca46ff92e315321c240c188c10e8d1db65f78d6706ca562c3ee93488e370ab457742e386664baa0a3c775028e0afe710848b1c2d051e3ba8b2120a6051c71041f195ca249a0a3d38526b24e0462e8d3d072627ec323855509ea4a8c71a93ed1c5a12ccaf38d8f06da4f0414787a910d221bc89688770f820724a2593c5290e051c0a2817d02ee030414886930d2a1f3c15f871b10b61fb43b686f303e20b8a3d4cd8f06da163c8e687510e9e336432e86eb015e09e4b2184e8851f0e4cabc8149057a0cbc3d387a9242e1edc3e5828ea7830e4c2dc97b72f5246ec41286930d2a44c49e053ed8a7e4f76bdb8dd2a5471c8c4938a190e821a6494f8a4d25454d66710938118ba2f1cac587a7276141f60849234a0a72c848298a2d0aaa3f5c95150538eea4e145908e210c8e53bc2448d3d178e38d41b98a870b320e5466c87630a7e38b46e990531b1e4cec15e88bf0f31414e32385550eee0dec9ac83eb13e6414c36885f70d1e195c3ad827b20fa21ea9acc4b329de16ac9ac852302c2058c517894d09294f5ea0f8cd8a757123c71953859c66123c7104ae594321a648274a35a83e338a3baca3509ea2b949d5938527ae1dd49ee48f98cc219b447c53e18cce5b129eecc31071616641b385bb105a1f8c26153d795f22adc1c585992ed25c642dd8823104a20b489691310fc6072402580068eeb166c2dd882d0fc642f204bd2830db6024e91e9447012e024c330866d0ee94f4e1bd932900454f3e1b2911d02ea50929e0c9fb1c42363c1b687510e9e19b4377883aa763474c6e94ae5a70a4ec42cd93ab0b7620b43f18ae5217b0cf4b9a4ae58712166c2dd8823225a07240a1882d0fc620948988aed06ce1d3cb9a94b10dd60ca457b87232726286485e874315ca1a6432087770bed4ec651a8c2727570ab49c253a9856232129bbc59b0b76208c896878d104a44c49bb91d3273f4734661478d963e474c6e8400b8f1a002a9cbcb69267630d29c2ca3527022c842dd8823225a374c8e98c5ca703166c62e5377963e24b456953678ce240b23d0c2490f414d4ea0f933b19614abebc98bb4946b28d495794ef055a357c57685990b7620b43f189b91a554abe51a935326ee53bc9578ca31ad2166449652af870e4abc9b3537d86c655c29bcc2a915b14dde51a93532e1228b4a778f5726ce2b949bb87e1100e16ec2de85992e7d4dde24b89b91a2d2b965788ae514122b9a9b3ca2d140228742cc85bb105a1f8c24b89b91b054d4e9b382ad26a54dbe1548b84a6cf53bc1568aef1eae35a45cb85990b76429c1b28825105a44c43f196c5075226e432e83292f12360a9b0c37b12414d4e651934b950e2e5a9a4c38707520ccc1588dfca68326e46fe532986522482987cb49087e2d2a975c3652c9928d659092eb1c4253bc71a8599125a3364b848a2d14694abe9579014a5d72c8469e89fb178e53bc71a8599072a20c4a3385bb12a21a4c34a88250f3644c499d9283288e17ec36d86f6a563469413c4981894e2602500c5ab2562426406680c914021a141a880a9259f26340e952b1945a4ac4964cb1106562c0a958c2a916222c0c5a18ad90dea0af41bf80af27624de2957c5ab09664264a0b80cd01b61a1284cc58f0b5642640548f88a54738b46e989d51b1d28d67168d8f0a7e279a516c5ab146a28b4054809d11a626340e84a2d8b5628d4951878f131a234c51647a186de0af43d0428f851e0c72951c37d025e06e2950c6911c6528b60ea8359145a3e22540ca812c0d4a7e3bb87010bed4a5e1b68184a50f0d9c0f24921a2622482909d3c9242541be1b98f348f671ecc83782271ddd1ece11e87b29243) (q (ReplayFast.packedGroup 6 0x1cbc543934b18222a1c523859b274616ecac587a723a633229d1c823104a44b43cd91d3267632ba9a5c37722b621ec3d388252696505c2dc8543190e3134635839127460f1a9a5c59b2cd2474c6ff526b811e08e2909c48f1909484607380e9006a02f28dcc2af193545b629e89e6a29f150c5ee4e4b95362ae49dc8ac48eaf16648dc87569a931f141ac932d14650b461b88671283e02643cc879f2c721f3c3dc82d09a3b050c91a4c25a8261b5a519c379015e00ccb7f823a884b129ca0e431b866a109211bc3952dd9051e18d82370926051a18dc2371aaa08dc18d8a330eaa55923a6d6eb23b90c6e18d8237028e392c5768d490e9a30941cd96b308c234ac5ca96e71a391d363a68d2a9c970a9c18d4de98cba26022e8cb3918ea37acbdb81490a86485c2e88e4a931b2ce463a8e690eda37aa18dc237028e0c6c5768ca1131a35263978d5e931b12f46958c250e9b5edc0a48543242e35242e8c68f078d0c6e0a382370636124e3978e708637051c11b831b073612f466392132f9d0c6e1ca85990eaa08dc18d85550c8e0f1c253898122ca1a3c32e87250eb61d043a6887a863731d459c8e4b0a86124a11bc23704b60c6c3449366863708dc0a385d1063635a498a934a8637174411b831b091612243aa825b283a352a343cde90b7117462e88147046e096c18d848b09121cbca0e8e5a8ba316640a382370636122c1ca91cd10d221dc3ad868f27da0f1c3558c6a846f0c6c24785d11ace17440a382370e5e35a211bc755028e174418d848b0912328c6a592110aaa191c613926b22ca4c0c1f582368ba30c6c24781470ba21cbc74b85d10636123c24481470d0e4984680916d073616ac83f95a703a603240b0914f131945b62478c8522da562c5f797090fd945b63d395791bf9174618d848b0912051c397921122da122c244872f1696321c72d8d030b360e4c2aa85d106520d046ff8db923a6052415e836d0f5d45b60a3831b0912122c397916d242312f4a16516d872a051c18d872f091612248b683790f8a4cb41ac942d015e00cc13d967501d545b62cc81470e5e0c6c245848922da14bca16926b16de31acac59211078d50b6673941d8c8e2604a09d42f22c949ae397848924d6191c1e3898122ca1a3c51783eb2e9a485a935cbd51bc22cbcac587a72af145b62cc848b0b7246ec412868f2b160f1c5ea514f929a01d40754f63a3ee06e24bad1cd183517d65438aa886370c6c2aa81470bea0de48a78f63184e0e6c2d5907f0192074c4c68075015206fc2bd926a8beb25d40a3914f0e5e0c6c2aa916d2826407c6b0853f153e2be41b985f4a8272bdc5cf89511add45b618d8555028e3d8c8a78c27073616ac0e9907f0192263403a941ca29f051c8a796b3028e1cbc7b1897522da321a8a7c1470e5e3d8c4ba831b229e0e6c2d5907f0192074c4c6807528255076259926ba4d627628a7d14f0b76505e2cc8c86a29f2094898916d25453d8e7b1859b0b76208c89690f3a29e2bba7b1c59b0b76208c8968975028e1cbc7b191d321e637fa611d1cd13773324bdb8ad892eb0c6c25390148637051c4ba872f063620942dd85991ad10c6e18d89bb282e307655b8543184526ee3978c1d2d6626ea60ed4170f362d8c55b941f183a3014a06c37513bb0d04490431b8e5e166c2dd8823225a0c6c57c91d31a6d0c6e2cd85bb104a44c4411912d072e519cb1587090286503429791710a522a448c991cd14622774981831b1fbd50360e1872f1377407c2a5932d137527765c79579153d25d60a3897513b937a62cd85431bd125d63978975281a31cca0bd07f202a0374a09d3c913b131ce566854318e550363978975072a20c49f68ac327e7150c63549758a5e25d45a58a1d8a86396a4eec147143a4cb44ee96b3203e152c561912f9876294463f49dd8e5e2774897839b20fe405480f83b32426037439f861ca25f44bc56649dd872a46ec4ee93ed8736484c1458fde943b051c99685bd1046051c397901f0a961aac50e8b4aa7833114b498c9aa6b3473468049758b320e54a3385bb1ed61c2441180bf225a25d4b159349a3265d32987c67d29cd4bae5e097b715652d961b98b6493bb30ec5b789dd15854a8e5bc8fe91935196632c8454a3cf1c1409a960a96cb0db45b251c5af2e03828d3d1cd15c146465c7941f19393dee7bd8543158530765b189dd183945c68c885430a7e3532530ca61166e14f45a9508b8b62422c2a191c4a2a712ac80a512f96f2277462251299782507c66950f3887e37f231ec63d0da9414e60d941f16f1413e60c941f16ed41365cb941f1945196632c835c9faf34dcbdb8c309ec74c3c5774ee98a865d3a2f0c1750bc13b9e1bf9170814724bc051446b871e11aa004c58d00112a260ca8ee88c1b18345444eb986723d8a572c6c121e52a6650c904e85f70dac89442e985f60ba24e5c5e51395227e29a889e8ff70e443fd442b871241321fbc42b07ed08e68a9824f07320ddc11c42c18c1e0b02518c373225d23c62fd88f094030d9475c48d98712479a0c7c18f11b120ce1b98ee680430e1401047fb829a504a02ac5871065013e02a804e8eeb0e1c1c28d2a8ec70e1c1c58389186116ce1b181e4892b0e148d34493af6e37aa0a3c493028e0ab46aa4493828e1dd42458493055a352a249c4950926051c6aa8b3918ea) (ReplayFast.packedGroup 6 0x152c25980d11ba20e441cf95d70b56208c43b875b0d1e27045eb5377849e57c23c6c14713fe001c249947f000e1e341b394c90716166470a854312d6312c6348333094e216e323885a9c2b4f3ca3d478d8b3251ac0038493178a316c3c68dd126ee1e9c0a497b7091244c490b8543288e1a3c70a94cb8cba153a9e7c82d0fc64f3aa35c14713fe001c249946d28d651fe63e8e2b17ce25ac916546b8926001c0a3859928d60e2c1b3947b28fe53265b688dd176d51fe853896b1872312c1bd96a3137151b6a36947ea8d72f1462d878d0f4e1e6c8ad933b06f6363241cc36310a51746411912d0f1a474ca6482b71be5124e0038b39028e009c0038493028e0e643e2800718ea16640a380070ba22f7c41c8deb23a605245f2c7a7242e0dcc8989660907316642dd946b104a20e467845d18b32051c2e8800717ca532c3cc933b148e36b2a65d12d23a637ca8b9d173201117460038b390ba242ac0a345d1828e009c0a389ff000e17445f38a471b5e4cec3cc912d18fa166c8e98df48ba3051c01380070ba1532660791d3198d531e6c0933b176d53165b6933b18712e966cb8fe91749524619781888fdb166471a4007800e16ac4e481468beb0ccca494299999657245bf4007800e1fb45614007a92217d4003859b0fda0a645958b5f292e52ee41288a1a2624f8214cc0070fda49843f685f51141001e2fa87ed16961fb40038ad9239a0dc4590953b1621001e0a387ed114212241278007015e4794a50865d145e0a6443496c516410a668968877233629c414c80e5131e15544a540078b36001c0018aa8800f166c27a912d10ee58aca2593c5290e012c38480070b7214bc4a548a189ea52ea003c823225a58ac41291310f3618640038aa511422c2c0a78096800f20b43f188252262001c41154c386ca3baaa5dc3971ed6166c2dd8823225a58ac025882d0fc620948988831000e2c822fac7ed1696051c1cc87c5297617d41cc859b153a0dcc00195fb15a152ee11c9669155152469f38146a55f199c6805053a39a33624a5c877225a58ac53881432a9d23064968cd28c7b1a7c31e47ed9182051c3f6894b29224f9c2158c870b32235c6268333255e414ca0c468386fe02bc3f394a70d0552de10882a0a94f0dfc12780af22dd52861278032a923252c3f6882d0fc626e462653d3925a30229d8c48f0b794abe6088c7f0ce2579c12c8c3a92971fb4a4841318262047c473c0cb019e00a23f6c8c111ce166c4a592af292e37f48e9838f225a1f6c71984970fda579c6db52af9296166c411912d23a637f415c88e727612d369af87e6929723044738147255e0e244ff859b1296235c5a693d32902381a5a6c59b1296235c5a69489871252046fb4b4d8b36252c2dc85430b76579c1c4859b06ce214c6f08d830c8e0ce45a6494b93fe166c4118825225a44c48e9894b239a5b148298cd29297208c8968389105a1f8c24b859b23a6209489888770d660a0427a93c5290e52244a58df6a913579c6c153d393fe579c6dc82590cba19c48f28d02a55f166c9d888d71c5a4abc32e867123ca3362957d5e71ba6363c8e9836d2bc9435e8e68ce2a0a719748f2504f94a238b24afd6070cba257a540d2db0a31230647381471182435c5409053294220943cd913127c2413a829d72d22ea4f4a540c14711ce230486b89ff282e2dbc0a388e71182435c9578a8113fe2094416879b22621f8c82993cf239a2d829e7c33d00454abe6058a8716d1435e2cd90d70b724a8c4b5838929114a8e66c8a87178d435e2cd8823104a20b4896879b0fc6474c86b911b279e0acc5bf50d78b36208c89691d3104a1e6c95748c1828e230486b92a329434f9ca0b949719094f4e6329381292d4a8e0a393e721ae2304a50882d0fc610ac24b882522624a8c9e989b916cd4f4e41687e3104a4f4c01183331865528686b949191ce317286bc8c111ce435aa20cfe91c65435e2cd9491292e38cc5f783890b360d944298dfc92d70d94a20896b284a1e640be90d6a923166c4118825105a44b43cd87e323a64ec488d93cf17714ec62cd93b1104523060a388e713fe2304a3f8c5d16de27fca0b8a8193fe2a02a3fc825105a51fc3f1842b291d2a062dc85bb0a5e150c6438c6b0716191c540548f86ce130aa3fc79b16d2550c9cb48c18b3651b42dc85bb28fe10ac4609489977252061b38852a8ff2f1c2cd8003276344b49d8546d8b36208c412882d225a1f8c8e990bd049e37745da9453a33651161a8915aa88344741b2896b03065092a1fcb7d056e2ec2a1ccb6f150e304251aca3517a1239e0a383990f8a239a9e0c2570d4d08e61278a33015e08e29d1c79b27814cd6412933527454fb64118825225a1e6c8e99128a7834ceca0f8c0691cf4fb40a3872f11ce4f045bc8b770b323cd45238b64a783166c9e09439225a474c6fe889716fd50e64118869292e47345c553c18b361cbc1cc824f148e4f04601888717654f062cd919b1046525c5f748e7a8721cbc523943f0b324f044738c44a87f50e41b98f35190950e61b98a870e5e0e642cd8f352872345400195fb19a1000e1b98002a8730dcc2cd8f350e5e59a474b5437a676507c660542d82920e3c83e541d90462094896879b23a6362699d8d88a7db051c9f6935b16de1cbc5f88399170a2ee48e683712c1d504e8e68b7ea7db)))) (q (q (ReplayFast.packedGroup 6 0x4f5e69891d318552a162cc8dfd07222a149d1c5391b9b1c54a344a8599265edc8e989ab0f4e5c24898897fa39a3432191c069064625fc5428dcd1c694e7eafb889a9b9b2fc42cb85390b7220943cd926b0736300c99d84611b992a164bf832300d22a142cb85390b7220948989441178d4d2e43b85d0950b0e6c29c8597000e16e4411882710ee1e5c9898dfd269603448c390790286412ca7080bd01c2019c0c58a0f06522a129a5c5970b72208c43b85e9266b4c4c696497f800e3a441918069000e166499a8e411796123c28285bb087e33744128d410f360e7c0689187049e4cec14e897f1b254cd61918069000e1664747848f292e10fc412879b1ac641e467e941f17d541e61cd8349849e283a191c069000e5e4419190790a7216e41a4882517a23924935d1311fd10d26bc881690692315c86bc14d1f190d2629c85b9104a1e6c8cc849325d64fb4a0e83491fae49ac0da5079af223a9c64a9497104644b48e98e0c9bbf382c8378bbc864701a46ef80072f22024c90985390b6a208c43b9313104a44c404983231fd231526efc0072f222fac8378e8e9b375edc6fc4c3f83a228d6a2c80e09467473467e4a0f81a22686afc91868ba34c4c5dc4069800e01a42e890ab2816268429c85b91046209443b9131141e27242bc9303273e4c4c86b4a0fa156283c86b90ab01264c4c6234a0fa156479432e875106924664bcc49a1a15638ba2e8c069000e1744a058e2f0a7216e4412913120a6502c29c85b9104e1e5c411887706fe02bc0dc80ff120237740a68335031124069898dd290b701bc07245d1800e5acc0b48f8d265a0de43e2835914665bac7e783b30ba24cb43e2835914660de4b59854302f64a4c766864729ba1d322e8d01f0e7e08d48134069800e01a42e88bc7000e0e6442d80d1084a49fc99283b317d6538482583550a72484405e829d203e129c4d080e090b75e445f585390b72208c43b832317e1174642d85d11c5e4524412879b27ad174648080d1073e093c8c18e2f229220943cd933b0ba2363a480c90113d645244118825225a1e6cb9689a9146927ae5438cdc92032404a3691489203502c4808e4290b70e6442d89dd81a2461c99288bb86aa57e242dca472f224d2c42d9149104a4cd49d1485b950e33f22e8d4a306f612bea7889ee884b461c068839f20f2460c02f869f236101a60038069084a2f1c25e83b317d6165c29c85b9203e2fc4411873f10ee30949898489125a2dfa212d79117d614e42dc882310ee1744191d31316ce024e1cb919880d3001c45d842510b6165c8a485391046209441387c70f3644c43cb933b13ba351c5078ddd146a36640a68373247a520c3a8837b0202117c49087d506520824257818b064601a438b809293bb253c25e943690b7390c25e885a884b001c45d84252292208c41288770f364c4c99d941f1ba6253c25e8cae884b166400388bb1c5e12f421289dd0b76122c72a49dd904a1e6ca0f8cfc936326c46ef48bbaf2222ec4ee91490a7220947eb879b2262124c99d897518ce503462249ddaf2238346cd8c94917722ec8a48823104a44b443b879b13524c4c99d941f18663024a068c46917722ec480cc611bae56ac00148bb9176150c48085bb13ba31446158c6f00060e344f583c693bb562c43d87a7278a474c34783c71bc92406412879b2676507c4ee88250f36208c89689012c5522ee2dc88250f364ceca0f88bb13bb30541bb89dd187d22ee2dc8823225a22ea9e7cd470926319a6efce0d2f6e32526cdd1d31b1b44b4001485b950e343a3c6c5971d2117465d08b7909270e4c8cc41478aee0d9ca9d85d304be511a003c007028e2ce2130c6eb2ad5051e0a393e71b36051c013878d000e098467c83631bbd09860a38007092609843c68d9b10b6009c2cc93cf06c6363460795e70ba2235c67953cf800e1e340a380271bd6237463a4ee9892216f242dc147000e1e340138ee906ce216c6efcee918fa37d44c6c59b10a5216e003878d028e0984013885b2bce2632478c6db11e24f7a42dc59906ce4ddc1d49607250e1f6c3f0868f0a5e150c43b880725c616ec384848910b6252c6ef537786724f3a774c38b071231f26efc2590b7216ec32e854309121b443238c689b37051c013814704c21e34003824f015e0dfc13d865d17a60cf4a0c4d8d86c60d8465a4bd3870a0e24625496b8712214a2ecd7b71ba109860a3896b0f1a09840038bd30bb239ba5e9c39f01a2575c0b193768bb30adc67844b18bb212c4a08496b8f1a001c5ef8c750bc30d942cd838912d616e40f285e105dd1e3624980071c41153e99d8d8c84c3051c4ff800709261e34738859904c20e2c1b38d9b176e26e419987e12c0e0794a0c88070d1e150c32e85bb17a612242a74d9b871616641cf80d12bae058c853937728fe51ec2dd88d70a5e150c244885b1b360cccb0392c10d1e023ca0780e5077200ec03a94151dd1366e3bb839f01a2575c0b18ded1bbe191ca35485b871616646c08d9b0666216aa3fc825105a1e6c3f1911d00460ccc0c18cc713c223b29e7c3331b0109862cc839f01a2575c0b18bc51ba242bc1c88e230a964ddc66b93cf0b76122415f864704c236343bb946ba8d61c94290844107b224ccaf8546b8e06191c2a5874084c30dcc99d832f057a1e643d196a50f9e21d41309446a79f) (q (ReplayFast.packedGroup 6 0x1a21a5c18b000e0d2c4878069000e070429c83b328c61cdc80f490f921e165c29c85b9104a1e6c89893532f35243e4f58bca8697062c1a547df846641721a5c0070382165c29c85b9104a44c46119438838333f45438bea831707042fa818b06f601a400380af0696136e9179299209609fc0dc434b800e02bca67973d00d2136c5d285970b72208c41287c722620d2c12783a1294e1a0c50b85e529f50d2e487814d2f6e308463294b106960f0e1c683c289b738bc5d6890f2f6e31720c5c1c10bea01a400387df09b648bc1d1818b049e03449cf418b9032266c2cb85390b72209441391310f2e2a1464a83350316019c68c95912f7e089c8354d1980ce518c39b8ed8992b376c7f48bb4950b05346e9499b97962a1472044db80d21f7c2d686e123ae1904380867d03ee4c3cbbc89810dae46244cd84db11d11f7e034800702d21f7c5d68ba51323435c4c88c46975b0e8489f824f06f629e49b880cb129a50cc5374ba5a27a123c72047df82d238bc86b890e8beb202403441c180d2001c5d685f51c5e165c29c85b9104a44c452c81c1174a374cbdb87df18692e961bf80af0fce197412785970a7216e44129131104644b453c80bf0ea2508c1b68c34921f349c2498c468383243c05785970a7216e4413879706fe227c5d2858f038203fc6e9814d29212966057837f245e5c248258f628beb38bc52c85970a7216e4412879b226230fcbdb93970ab61a842fa4a599c5e165c29c85b9104a1e6c61f88230f8e29645c8c14d28c61c246c7933b24f60e345c84c3f9afe4cec5da4badadc201a25d2cc5f092634fa542c48f1fd20dcc4a8866710e63cd471b877d100e15cca4185bd079a03fc29783c9257129662cb85390b7220943cd9397121e124c99d8b90921f30d42498d188fbf5a4c63245f5974a4cecb498bce8b672fac99d8db289631974b6241898ec6125a034c5b3096201a400385f50fbe3a442cb85390b72208c413882d225a1e5c3f1978b121e29641cf853901a2073c0ea81430af2529407f833d0311296660d937d18ad243e7ab8a590666243a52cccd3055234da3efc7df14b23a442cb85392076079247cc53903c91f7e1b18361198117d647c85f5015e1f7c2cb8539258a16e432e952d104926b61cf8a0e8beb26b41bf80af0fbe46642fa89b1ab4a4c0c0dc8579023a234c61f47df815e533c1bf8e0d1d3a26c4199853f2b4a06e44dc80ff023a1f7c88a878e91f326b452c88f8935b0e0c7ab8349085523e647c890f8b2e14e494348f99b8e5c2475c8e9c8beb0ab461845b3896201a400388f90bea2ffc5e08b8d0b2e14e419983850b6517d61b285f522922094416879b0fc655c489445f5921e38342fa8d0e91f323e44d685970a7216e4411882d225a1f1c3f1978b055a2a145bc8ba11782093c1cf80d106660e140a6829d2c9a081c9da4a8586ca16e4412837b1182456c7ab49ad91f20dec5ff890f1c1a0d94199964d25821f7404791310ea20ab432e87e71aed23e652c88f90b2e14e42dc88250f3626b41c28d89178126b62dc882d0fc6125c0f28365176523e64878dc7214e2ffa258c0690f2212c240ac82d0fc6523a183c35b06aa0c1a3b9c773102912c625888f893572a1c5de48f980d2001c19e88f90fba44c451948eba92e3a3a40bcd3105c62e6a258c4b100d2001c40b859911d614e4a3d8975905a1f8c4ba48eb8b3223ac05794cf135a1f84403947b292e26aa4d6c59912eb0d9c79a934091d716646ef833311f21f743f088070b76525cac58bfc902f12c403480070f22166415688eb0fb61f743f088070b76235c40b80af299e3a1240bc6b3067a0e2c2cc88770eb61a3c8988367283255acac588170ab62e6a475c8eb11f30e2c7db48c1867a0792258c069000e12c43c8c5390cdb0e2c2cc84c3867a4a1a258c38b0962130c336848f1b8a09649db86711d365c24686466d9b66130c2cc833906c2581c347838b09120964330c65d0da5130e2cc908f0b765da430c8825105a44c43f18a83135a0d9c4dc875111f21d3a258c4b10986123c5fe90b91b89130e3c884b1091612242cc86610f2212c41c58bad2b161f74261466187160ce4853960717b21a3ca65825889631e442cc908f0b765da4412882d0c321e6c89887e315062eb44d6911d2b8e06d4a2392830202117c330866d0db612c245ec825111744c48294459900a1162283c14b03150f0e19a8fc08647165c44342398e2a141a034c0690646222c71a800704722a1474885970a723a5c24793e31a0508e60039791117a123c1e185390b6a20948988c95047225d429c97b71181325645e848f078614e47eb849323710f0e64a83c31c1922f67098ea7117a326a8a3c5392cf9222e1918069000e16644459147091e38bc29c85b5104621dc48051479bfa39049898715127e053443e8d970ef64cbc8a38e3aa27b31841e18dd6950b0e6c0579303047615e49d795a7246e074a445c32306f216640348007150a4e8c2479497087e208c41388770f2e222c29c93131a5a27248c391e90af2050c194913d2515222e247843f06f2358c4e4918723d215e4945923700be2f5c4458df8a74737f41c893a31d1d2a162cc8007150a123ca4b843f104644b443b93df01264c4c60f823927a54f7e247843f0b32001c9eb823927be3c1460a53df891e16648e98f051999) (ReplayFast.packedGroup 6 0x1418d827d874616b413e922f2b4e4a64a70904b14d2021c8eb431b8636165c29c85d917a6153c19992868a9f4664625431b9bde389463b876906ce2632002c97f0e2e01a48a48823105a44b43f188830a9e05348a4882d0fc62094898879b10461f1c13f82cb051e01a400389b9178a27d4755923d2906511c94181070bf616dc714831b0cd2197c39380051a7516dea3885b71a760a9c66b454f80d21c5c4bf9149104644b441687e311062094898879b0a72165c6e88bb72d8a0cf413f828f00d2001c2a787a8910714e42ec8817223626e4625471784fe2024147454f8eea27843938cc684ff0a3c00387170b5a09fc52c89c900d2001cb59854f0b2e14e471093770eea4a1a2a7ce2519ea0aa46ac427f851e1c5c034800704fe14e48a48825105a1e6c3f188830a9e26e4a6348838b5a27244358819245e12f480f904b03fa5efc39b882a84ff001c0348717051e2f846d48109253248bc7bc904b04fd1c5e003816900d21c5c7c68817829a052c62545d98bb2316a38bcdef110631da387c36d0672205a18dce292012335a147c069051e39c2002c31b0e1e1c5c00249eb8a720e446e6497f80d223060038e6a851f01a414780071cd614e48a48823104a21dc89893131182001c034828f1cd645244118877262620948988dfd0bd24024695935b198d23066e88df307165b1440ac6b723751e462cc87990f361e8c43b882510ea4f14b3085ba84734c4c0a68238851f01a4003828f0f2239f48a48367105a1f8cab88df48f230a3c4608069000e20544bf879103820acc67a497f87161664034800712fe14e4261497f8716166463b836710a637ba40ac38b12fe20548a4497f800e01a41c58599074e36a41b38339150607943ed87dd0a5e150c43b91311c9e4b8cab586470e121bac7b4428f80d20a3c71588c12d66001c0348e7d0a7248b2147c8c1051e01a4003897f2292024c4118877262627ac625497fa65a3892147c069000e0a3c8a4882310ee4c4c0498dd12d66312a147ce251b520db48558d592d6637bc1478c76918325fc034800706ce285c5f08be70b2e14e41c588c0942f0d9c50b9149105a1f8cab88df50a72385250bca3f1cfa16641c590b9215e37bc19989b91ea2581c83287db0bf6192c43b92e313331c3438986f692ff25fc034899913d7253c71047d7872a5ea43eb870b0e221dca4ccc999229220943cd882310ee01a44f58be726262eda4f5d33b1b5e4c4c6c049b184aa00a22a7c54f178926664bf8069000e39f4712800700d22f842cc89992676253c6d449998f361e8c41288750b72150c727935d130125fe4bf8069229226644118825225a21dc3cd933b136227ac63e9313189527ae8a48823225a26a42498e2b148e357a4d8d4c5135236ba4cccbe701262db24bfc0072f2201a473e8be11c4a001c0348c7712fe36a41ba834108c237bc1ab95271dad25fe1cb8109133248d22dbd4630e3a475c34e947113e607dc4c082bf1c5e165c29c85b7104620943e3879b172230fa1e1c2bd078523ae52688ea92eb05340a58c4691d715843a044b18dea4fa222cc7990f3a11643ea41c186fe02bc4d8418b829a0cbc1794069800e01a40c581c1096223ac4ba9149104a44c49f0935891d7001c034818b038212c447591491046209489691312f164f8464248eb896223ac412913127c225fa258c9eb096251c450b9149104a44c44dc91cd1991285e4dc8ccd055234c2258c4b113d71f743f09131100e452451944b1896245244118825225a44c4bc591cd182112c64dc8df88383001c03481c104fa12c24bac5ad139227aa258c1c10316001c4ba84b091d7245c47544b1815e0dfc50b85970a7216e44118825225a44c4bc582ad09624f846174a17815e0dfc48b88eb104a44c445e8a17096312c43f34a17a7c235d24bac18b00d2001c4ba87dd0fc244c44039149122e16e4b6285430cba260472a4975aa3e0ab44ba85970a7216e4411912d2f16309a4bad0bd1855227615c889b8566306226dcc2f056e301213ec37f015e136a0e0c27d0316001c1b3889b0382165c29c85b9104a20b489887e32ae2504a44dc27d031601a400381c111364524412879b06ce20b43f19571055a22743cd941f22624abcb62489da8e2464244dc3670382452441687e32ae220943cd941f0bc23022393c3a3049e44fc06884790e4e0a722d9c69d0bed09f60c58069000e16cc13e85970a7225d42dc427d800e01a40c5827d0b6507de37087010cfa19040fb427d8b2e062c29c85b9104a44c4034956b0dd6226c3708641104a44c4b62865d2a3e22740fbc1f72ef2462413e8014913b20b43f189b9113a2e3c5d189b3870e125a44ec82d0fc626e4412879b26760ab468b489b8b2e062c29c85b9104a01a4a8f8823225a5e2c89896c50cba260444d82ad16c5226e89896c50f365bdcbac91a51365205e1c381e48b67205c44e83a313d6093c0688479053a017c44d8e8f0b6645749f049eb9ac622f61588e8e913b245c1b38f351179205ea8f889d0dc2190433e86d71302122440b85bd1337150c72a4817905a1f8c1568816921f1a842ad48bd97fa1784649489d855a30ac2f08b9a8697053444e418b8316001c1a588bc8beb52d4661434b8bea0d2a45ec8bd1c5d0d2e4cd818b0696243c45ec5970a7222f42dc499b800e0d2c717890fa62a))) (q (ReplayFast.packedGroup 6 0x2b9aa8ed47b1ad154665778d2d0a7e0b8c6b093e90fb954562cb8e8eaa230aa467e55078b322fc2a82d22f2532032451e8073074616b4ad3811910320d0c0d69501af7e5642a7ed14917d553b61588b489dd3150c77454eb89363df2a74ce89056e33eaa73c2a90562341aa72d5ef0e32152c8289275249507ee370834303f5538e2cb8b44a9bf128437086410cf61b5aa6dcbeb0a622fa2a6bc3311779534e2e88beaa99f0cc470951f181660dec33f91f0a993201c8a48e90a98f0ac474b503da07a17da78fc37b0cfe128499f82531e3e1ac431086d6a98b12ec4694629800a2aa22e7c3670b320dec99f82531e3e1a3c35889832376581c314862110f614bc19491310b9e55aaa59c58d120952a60038b44a94f0cc458c54918ac22032a47c52f0a6214dc555880d154d44e62ac92cc94c744e49df80a9013a298a966d2cd02524b340ae807303494e0e2979382a8ff16648dd96071306060cbcf546d93c25b12a35d1311019203e38a9313101e5192a33c71528cd514e15b8cb6a8733b94989543786861594381888f0e961d141629648a8472484412541da62621dc00154158a7e3582a06c7032be94fb646b8e8891f3165c1c28367066623e29f4c58d14614f7e25080b30cfe261c0f15205a40a00f401b80e0a7a72c5c5ae871516a943b62d4854d236e1c8c50d90eca76f0e3ca5a87a70f361edc12e923c810f0e8c8eb94632532021c91753b581d2038425080bca767128405880e6a75f1a8436a53a3894e58929cfc57720ca59ec9605397894e5daa9bec39b26fa4d8a3ddc2bd071a1eea234c58d08d127761cd89dca6fb0d54507537789425bf29b8c25f0f6d4d9e0ff968926cd241e039819b120d4d9e9d992fd0d9d4d7615e8209296a054cb0150998ac20f4c8ea844f090258340044f0b8b8a426277acef31de93c261a980fc85930044006816e810f021c1644ef39e123bcc5c84f098822107420f8ef682f73dbc7ae817b1d593bf678590d308163bf277acef51e114d6602283e4a6ab305c0f68c408fd3003c3f4535380ea01bc0144fbd80de035a722c0ab29ad08a67d282291f791f0e3e187f985720ab46bc47c39a860abc72244d3a0964812170c2e1079615043e187f909a547c613c827b03ea0d641288a3d03a6073c2bf80cd0232490a3aec2bd0eba47c49aa53418bb6457ca7d52cf80be06aa966d40720d2234a531ca3d0af615e40e981d106ae03344698a6301f94b2600092cca5734adc8e952afac46068a945d797017a2614aaa527d8196503a93dd5db0045495e12487cea46f091c14e51139132444a799c3351e6546468c88e94a45b35ec1048e10a3d7152c25990fca3d3158400451b98936158ca5951918d2235928c4c25d0f9d44f690093b3090944a603c849b01c5248e2978922a22b126c2b183d32811444e240848307be11440144ea58b423a92876d5ff0a4d055608281548b3f167c74650d78a6a3cca4cfc99f280d42f692b86d0a11f0d6c16289f8a0db26140d24955849e25524d6c5652fa91e3e12789ac814702bc469878f02b6028a835c1230375417615e832b2db1252e0ae855903551fc63f8894a939b15944e650538662314a81dc06d00513f5e8ed8565068601e441749a380f2268a08cc119025200a27e0c1432b193ede1b986f52ca64574af147a58f4a52d27b4c54d24f93d8e00581149de3077c0f087ce9db32a6c0a98aa29d730dcc1b88a9c9c970db41b98aa09b13568c8e64c258c7627cc2fe497f8d4248fc39094fa8e3716ac96746a98d522d1c38d8c2512fd345e15e9600984b1acc9a896e10766154439b9033184a2d2a64acae70e2a2bca612cb110e2a2d124bfc71b168e25fc3544b2d8b4e4c5a4bfcc2521561acc2549351264a0ecc1ba939d0aba154439f8d1714b21b5c9d9897f15ae2c0464a8b2c92ff296498d84a915b2392c6c4941f0f3244b4b67897e9b132a845538c9583da2172612c6b309524d441d987370e7e4504612495f84920b4238dcb470d52362438d8b21263632545619369095216844af83291d3a4b241bd892110f61e9c9cc962b062a2c4274ec3311545257e2d0836712be509446c960715461f6c0a9868f155a42842a8871f1295393e2c384ec9c2b5a8cb9a4e0dae6a1f6ca2987dc9bbf190433e86d68e371c6c59044cf8dea133a6e6c37320d9257e1b3838b12be41926d4d36915511aae35587989b1334645904a5994b20fc268cc2b315b1345e82091b50dad32567c98b4a987f0df4a52811d109206fa617cc0515d2308e1598ace980b4de4590436386c65e720e0ca2d03812f9e14885d297c355449cc4bd3a96a2d5a5d2c32b15452e8e195846a972342ec87684191e152bee8cf921b2e39296636f8a58950b26345774a69aeaa42c47784a598c56464c1504a3f88961894221498d8d222d2a354cb47131a1aa43448a3f167e52a456b4a3f931a1aa434494df26ce2b82519c69115dd1aa659c93692dc24d6c1d983290d524d44558932d0aba2c248f586f516a11aa6333902d0d5240bc35d86b9202a409c252943a942f15442e5481d81da20724fac3292e69263659082b9169125fe57d94b5160909fe8eb94ef0b1609fa441c37f11291766391801c8b6f0e2cb4693c512f21e9cbc3454fa2aa3fa218dd53b27c109fe2d6911280d319042fb400584fe0a3c03480070e2e) (q (ReplayFast.packedGroup 6 0x498e5d09597171d473e29882ef02a6473a879c55928bd25f62ac891291e340242489342903b0dec1c4859b0b721ea499488248307012c40e81b2814f01b405341558b3644b4a3e911b03964b044df814f12f902461b797a1012206cc016815482fb347c57780fd11e21c5c9eb950502fa50540c1853924c6549a0c1c59b0b725edc411912d1a6226a469b417da7ae166c38b8341282a43cc2a1853f2aa252041cb8feb030605f491a50f38b3616e4411912d0b3643caa82c80911e14f5e38b9505186216649d68b63215e30a42c693d7229216e46159025183954161a0872f1856307c0b4814d2c3d498e9318b9aa9032e846b890251aa550569d68716a7af16648578c29104620948968a3127ae27ac60f497d805a1dc2478caef01fa54144788c270b3625f42f0838906ce214c5c7497daa2e0012478d32f282a00148908c27265e548c69e859b0b72209489897b70712466469b948112fa327482a91bb2d8a55ac30c86638cc623c2a91c005265e309c2cd93ff2242545ca91853f29030e24a408d2eaa470e242cd91992f6e34c439182a51432249c943869906524a7caa355179a4e0e3cbdb91990a8614fca91550581fa545c0028c272a0a14e42a1853f2a4617845cd955197261c645cc55239a8234e438c8d3e902b20544765517800a03f482b8c27282a5416bdb8d2729bf0ae469a51cfa39e349aa68cb632f6e2e3aa35c48928d5473e69a82b71939083e518882481fb03f44a7820f1a3d03f610780fd1a79472628995129e6748bc0ab85ad0746569c94c96b3239e0d148e48a751eca164cacd4941a45e4a640648a3d00e6055c2d683a32b4e128444c80ea8f5b16b4a3183b30942472434e91cf0e6a1eb200ac4a10029083e799820f0fea2502881c5c5023e073cac380e29e67083c07e8d8e94d71cccb36856e85db3bb497e959084fb1554176420f841e541413e446d88da4a74a68427d841e03f44048b2104fa0dec917929901920e8c2d695a714d6537c8258a7f2a825362535c809245e050c516800714d62f1c6e98e2d06e614fc799427d90122c8440485ad074653bc13e800529be38bc881858d289f475ca31944f11fd537ea6f8004a9cb124470b5411978e1e6ca0854378a5e14e42a180091c3529ae2d68a6b0e465392a08d4851c59190e3219516a817330c1e08dd4914f229c46b51038b2e4524412879b2262440c5e390af2012336a95ecf3515ad211e91e9447011e211a2bac4990ae942b62488f048ef74af4776420f81fa548c19f820e8eaf33241558dfc841f083c71a445b8a6238b218bc5e92626376a107d139286e083c3568dd31c5e38cc71687150d2214c43ab9109092215b470b420f9c6a5554aa89139281650dc10791f11ba638b47109313095a14c443d887f282244c4403944708b616d2107c343072a374c7168cd90e2a4c4c1b7824910f621f43db877b28ca0c5c187820f2159555689c8e2eaaa3298c5e3554d8a6e16d2a91c0fd2a46253caa6554f9672473456c554daa9a2c825e1c719178555361478a39178d551e3a192bd2ee154fe2cb94430b6954e638c8bd4921b17a45f741b18b1a24341e981b12a4154d68048b18aa5b16347be8a311c354fa671d93e91c81548e07e9523051e54b2a99d3131615548e07e95232a5b253c590552381fa548c2cc894f2a5a253c2cc95331c5e27ac6e955338b1a28c438c882515da385aa96d0af1c59548e4a78e34aa3b2b6429f854319f64094673546d9d563422a21c5390a622d4a3ebc52f0a7214dc7be8b3681df0e54124836f28e646ecbd488ed1046209441686930e2a19bc3e7879b14b61f5c07781b281fb03f41568d1e802b02c44f48015006e03aa1dfc3df07ba0efaa1cc381010d2506be78d828a07129ca8e40a3a0ee4c0c4a081170afa028a08dc0cd0192046c4c2850311a549561548cb6a09b0ac46db4af7904a2bb62a185b883f702cc33f975303c507de3cd913128d903f615680fd288607dc53185b103f62bb45cb41fb9fae298c1d185ad253248bcad380c902ae046401481fb23ae164c92a8f652b352bb67eb834315da2bdc6af8d71150e04cc656936110492bde7eb834315ee4d847eb8af70f36298c82685971a5650e46ab4af790f6209498981331a5d2bb66988d771ad61664573c833004107dea2181f715ce09f40028a9e95cf0a3c57741f7a8860d940028aed15e6165c5738af915ee2a1c0fb8ace95ef3cd457b4ae795e6165c001887726262b9aa21d139000d03f61568a39288603f45cb551d80f2556207ed505227203f43568343205e22dca1b8d61026620943cd91312d8a197435b89e12f1232aaa1bc1e70c230deca1b40fd86860d948f884a103ce548ca8e88250f3606d488e808f01fe039c07580c9019a01cc0148a7f147a184407e83512b41548e6b185311ae23294697931310ee15daa21c2ad288628e45cb5519901a2e4aa21c2ad2a32548ca9394432a59548e93195232a5b51cc6b15263a4c6126ca99952d15e554ce29c9532a887510c41255338a86353aa93d5270a7214fc6b552638a5e498c5798f7d2a5b14dc57552638a5e14e42a18f7d1a9d048694a812101f6498aa93caf10a622bcaa21c79b223a510c5775523905a1f8c57782e31a595466a7782ad2a465464a8e55239eae0d94412882d0f361f8c88e83a901fe50341988d2f0216) (ReplayFast.packedGroup 6 0x6341e781f304ba0aa476a89ba86030f3c18095e7031a07cc12e869312fa1a54378c2a919f51a56931853f26f10c06af383008d271ddc3918a1920de249c29786990bee1904a8183290b360e4c943418d879e09740f9818d0eee1a4c83483430ab228148378e2d063214f434a825386f619fc99f80b31c8a4c3c49784a104a6057c0fd847f12251a561c9859b1c6a2f1c70b8cd91dca1d6438487450dd634a4bd143198ab241bc1c9859b284e16e441188251c6a2f1c6e9912d10ee260c1b9831905221eda349cb210d261c64259854b0b1a1a542a18e168d2b166c2dc88251b9a2f1a349c59b1c5a235ca088824831b09744be818d2bce38b4590853f06020e4c2cd85b905de208c41289fb1c6a2c8466c88772262260cbdb814504920dc4bd186950d261f3c37886ed0ee50636af3837d0b3641bc879852f0aaa16e4243882701fe38b45908dd31c2e1e5c0c6526385520e4c1e28d02a3df0e4c2cd94270b720bbc4128bc713f61e6c1b98182a39f0d641a8933e83e703f40f98c809f7b1284059817d03f507ce07e825d079e3ef4381854b03e604848e7900f18b9473e1bd867f267e02cc49784a1271a47bc0754fbd879e03f412e8c5d0942403c1bd933f016607ec12880eb1f7a039a841cab50a7e304a837c7770e4628644938699253e17dc3208740860302c41be8487094219fc99f930f03f609e412994cd0aaa191c180847f0e8d403e1548c109ed35d242404ed586f64cfc05984a104a2039c9a280ea879f0f3c76a8e8e9ec700145ab4ee1800a2b1a76ac3cf04ba0ac47174d6f97d617845a24d2980f22e4a401c52f0b622c943358543100503c607887ce9a3b2fdc29e8bda879f09741e782ad1c650f3e12e82b1079d32764be80068aaf40245b043cf81fa31741e7800712fa166c5e3906f1c410f3e07e825d18ba166c1e7855712fa28147168bc71c6a3b949e345578aae1c645908e351c2e2e562a192788aaf2c847168e350a7e403a1e7c3930b361ddc39183cf20d225f41a18559140a27ec7168bc7121214f470b849b00f2155c44c8b9322ae4a0c66c84c71a3a244a5c9c86910e644b43be81c91f82520a1e7ca65164238b429f83ce94cb16a439193930a965034828918c92130e4c2cd82ef284e16e402580c1104a44c44844973800a2c92484d1570ba9223e52a8f628f273214235c49118d50f3e9ee8b2086270c4c15882a918310c4e63282ab181509760538d1e82fb01e453240a782fa4d1c0be825d062634f423583cf28ee029c1bd83431a6e2e3c69789210aca1c0c43d95670e891c3635a81f58d761b0449e40a782fa09741898d3d08d651dc1e78343014e1c3493181f517351c361bd89210c2f1f7401041f5a8ee0d0c5cc945f025a557ca578a0507f61e4c0fa83e4814f05f412e83131a7a11ac1e7859b06ce1c346be8617014d1c360be825d1a7a11aca3b8b97103a14bc1b383432a7655ac32dc6eb0e8a1d2c19881dc8c2f35f46b88f35140a357a1e7c59b28ee185c32d8b97103a20cc29e83cf2e691bde3239246879f51dc1e78d29044a08f411f958f00f2191c770465ba9be185ea3b83670686196c5d086171dd6517c29e947a8cb7166c57346178b360d9c5d08b9f1dd654ec4b9446b862603f40be825d1a7a1d8c1b3837b121230c42cc846b185204b42b28703111e5ddc3c9835b058a307cb8a94191ea22914b03865d0c9617ec3ed868f0cb621dc2fb92e30c2e1c3437b446b8b320d9ca3b8b6310665c54522431381fa05f412e8c271a7a51dc18984d121e60f3c6978b991ad60cc423543cf879e2e3c6988a8b8a6220721e7c3890b362e4a189cd3d29be05f407e825d184e34f418983cf014e2a2c6ba40a787120d9c2cd83431e6a25dc88d81cb296a050c05f8d6b1ab24a5409685650e0607cc05381a8879f05f407e825d184e34f418983430ab21c8c2d48b951ade52bc7b483cf23592e5615c8d3c8627537ca3b83890b360c4c5c9d5170a623b52189d4770b361c8c1898ae7173d0c4e189853d0eee51dc1b3859b1e6a25dc88d814315ce2e4c5ca849b0166244a189c5590712166c177928702860c5418995b122f2420a545c3670b36548a489c55927fa2a44ad8848307d62a2a3c5c38f0b3616e41779427104a05443cd85d500fa48f21dac37b284616e212ec17d03ce54140be80fd04ba34f48e783b50f1635c46b595971a5d1e2e359838906ce166c1598ca7195a14c425693fb05de23b482a91bb2566012c325871101021e2c95643b58ab2244c1da8ca51ae22e640a38d2e876b0d9c2cd82b3195a32745bd8eeb2a7620cc8ef956b28fa1e641da545f972601e4323939722f256428e7cd3d0712517c8e7945f0b3615644898b971dca0acc6558cad0d6a1aec9e2550581fa5c34610425d83ce309c69e83670b36097487995051ad634bca91c15306622362a82c3892a0a14c409982ef104a054c3cd9131193a5b148e689e11a563e5c5c75505aa0a34c2a8bcae7173554161a1948186623faa12ecd3d0712517c12e91cfa39e35d415b8ca684bb34f42ac891304b9517e65282b71add09761c483670b36517c6558b9f1a6a15dc41991df225a446c18787cf04be0974262545f856e328a9a1c3890b36208c412912d0f36446c0e59343223950563239396a1e70d0c50c90f3124e4f5e34c929ea6875d6408881050ee1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129c364868f0ade0ee453d422380de00141658c47000e034c25794e3148e51c407c830b0b72208c43b822322090c2e2d8866b0a620acc56d4229800a16ec411887704524412163d0570b7103e6002800712262ab2069c2cb188e01bc163839f049e0deca7880d10ab6223405580070e4e0a7431686a72a8244fc07c80d2858f01bc100c005000e0802114c5970b76208c43b822385664402100d4e3210502e68bd959080df28e454484a10596311c06880b9073e3dec03782010e0249c41ad83551daa4afc8c34201840201ecb1891ed2b89080625080ad01cd01be7bd8a89147212841658c4701a202e4a38839f0c8e01d403781630fbe1c0493889b1058e080415086d122f6110423d80e684030b2c6238701058e0d541ad83290c8e291c2d8869f253a0a5432182011f9e0c2c07f91d9045229ec335822309f6173a163c737058e15d23efc2cb188e2a247bd8a390942034405c839f25021f7c93852818df615d286dc40921b51c0638086fb0e7627bc36a4f7b8596311c54480d1094203a23efc35b06aa544c95495df24a61f7a5ebc55507ad2a261658c4709e60b2c6238f7b1e3e08d601389c9230e08d4813928117ad08d612082351d9a3f3c544972924a6126c9154f7b8596311c78f80d114723dea4d0c39f13413dee1cf81d5039e16acafc83551ef52f5e068839f17ae0a7431093c0a06b417cada4ed5807240d21dcd7a72ed229820b1c0d1073e575c0b181610772226476a52d386b60d5421b52ad86b60d54b164437ae8a2a520bcc621287a4b9495286a70e8a10ec21b911882eb05d40bc52a9ac5a58ba931c4911691491e58683311639173e4de89bf0b9d4416568931315c54406a998b2a9e2714c429b8b30934f57c44d8835b2c591f7e91581d6895f0e7c12794a306f612bc2ad463d8fbe3c4a2bac4990c7a25742ba89a6936326c4af850f38d3e52da841c00524c216ec82bc8251fb744c4aa74f979f2e1adc35c90fe9f2f441435f91009ef7412cb1789a586b626921dfc4b30b1a574422783be9e3f03441cf824f06f6156c05994f111193b76127837b286511b6030846c9dab09544324e51896658a2395c5df0bb61caa490c9211589311e9968c469c8b32348048c129bc731544f58c9a9b370dec1b39597296a054c55987a726522362623c25d055a311c5904d6fab9e060a64ecb0b2b2e2caa623c14104ba03f4156849318b92f9e27a899182d226425eec53116852de655e94b516152dc62d88b2915a63c142479009163e21cc82b88070cd616e24fdc2a9156926ee587959716812486589959716a5247662389eb18cd244e18c8005150e2b720a0d32d028121c62a194eb1cc513362cd91730b7109b68e683710ce209b213ec141268e09f21d7cb8d215a2f7213ec25d0282133400393ad10e21284397827d0b1a12cc1a087030a964aa478f9253075d09f6003859b123a0d043bb827d0d26298434793c5242e244c5548ee5168524761c9859b284e16e4411892116962aa448e837317ce2c42490d7b71bee166c2dc88250f365edca428bb890e321c412e49138a7e150c0a48de290e3001c9d6872f0d5a21c44898911124214bc1a0870314821d12490c59b13760dd41a08920937714fc4fd8aa892432fa47448e8b124221ec9e349138a5e001c48984b30b1a26ec55489511b9a21ea4ddc59b0a8626ec8e987191bc1244e2cd891315522d0c4fdcee512a1244e1c9859b0a7e244c5f48e891d1607241b9817713a71e440d949bb8a861e9c2978913096616346e6953892271eac43f87a70f3614fc48993c71d1121c62cd85b9104621dc43897b712a3276c5a549139d162fc41e08d0290e337f44e98909177113360a0934709991fde96985f68f7301cc81d43cf879e321a34ace51035515c62ab8b76899b050412e80fd099a001c397834106ea4eb42308357239e09f464385710a5e3dec83a870315291a4e36986d50c7625722b8c5990b7220949ab8b6e8a4303fca0644cd8e5e001c9d683410216321493c85e9087e21ec8989009099a1c6423544cd86ea420c4908a9b0a7e2dc2085c00719362b345bc810b18e614fc38c8c8e8217042c647858d1462505c8f0410ba90a042c85789510f3a1e8c2b88489100a21d42669009288e0f2460d865d25850f3e3488c84828309740a082ad1c5d09b643488710f9e1ee415d952b04d90c660028b3c828305041e7825d01fa0ab40038c5d193a13242ac8343063238b429e8e170c8e01e4253924689930d0c38191db025a191c03c84a70c265424290976c876b0e4c7ed942683e70dec1b38825105a1324490418d8f520ca41da4141879e09740f981410319173e5f9853f155906367178393031a415c3498d6f1d22557ca5785cf24a51a4e717818d20ae13446b7418d8d260634742853d055239543fb8cfc8d2712841be93ff1f2e121c08e86930a5e544433f933f03f624bca66864700de491a349cd9b16890c06323856d00f25dac3a483f90351094e1b98edc831b0e4c2cd928705520ca467e83b517d50506180818d0eee0f3c0f9825d0d261a548348a0504a614bc83783671226522c355874f055233ec0a08b8492270aa46814695879e1a4c180818d04ba03f476a936f05525472349c18d079e07cc12e869320d2156483793fb24c602fc1bd867f267e02cc722892f094201b4072469381fa) (q (ReplayFast.packedGroup 6 0x446c23d8b5f16322f4c0a1859b0e464e4c8198b5110660c54a12447b828e2c6214cc10b01a60a6423d852117fa2f3c1c491988a43178472085392f6e376a23dc06f01a60a640858c65192623e462a42998216034c14c847b0c5a2f3a23dc59b09ea17848578e3b27d21c0caff882515da387214cc06f1909042e08580d315b20adc590410b81a601bc0858229053211ec1d78b81171225dcbc5447b80de08a42f0847b19ba14e4bdb8cc288f7402478288730912201c8a488030b710a6603780d3021608a436e8c15181623e4604410b81a6042c2cd829908f60ebc5c083670712214c5bf447b8b3601bc2f090af08f6338c5328cda88f742bc80488730efa520c07f940d1c590a6608580d305320ebc1e0c2b917010ebe15b8bc685331db407f940d0531042e03783af021629945b78c11201221cc63f877d07810ebe03780d3075e2da415b8b60875f166403780d3215e0ebc43990091c8a302c38195ff08d61ad21d7c59900de1df440394830a4211ea069c3af16920ebc037880901a65e440b287271d4e14e4bdb8e128e4f024c5fe90af1d36382cbdb83758a5e21c20b2cde31925034e1d7806f10121a1c2cd80d3180642bc75087030b1a57fc5188af71ccd034e0378809075e1a1c06981650a863b7c38c8bda82cb5edc6fe40d380de2024343859b0eee034c381858d2bfe28c43d388251dae16e42a18de681a7166c857834106ea01bc1658c471c0a052476b97b7242e48643d3852f21161a3c38493571f1a035416180d302c91a1e5bb8c9b0b3242bc64687030b1a57fc5188af718e10ebe40483af15b201bc5618b4b0596311c1cc8eb9201221a4afd8b10875f1c9c1d786870f1a1f7c68785392f6e334a3efc70301262e243b680ff295633344b78cea8f1b166c3c6809328da2e323c6cb89215e3412343c3af0d0e4024a6488728d0f0ebc3938687072e166c1658c470732402485683710cd2466443488ed2bf614bc5de94eb1bc91a1e1658c4707320e5c8cc900906e219a443488ed2bf614fc70043af8e4e166c1d78687171a42bc68487030b1a57fc259854b1b9a5e048f046878d0e1c0caff940d01fe1db45bf896f17051db61b989d28d0f1a1c5c3876d16fd1a1e2cd90af1996052476b8be51da10ebe393878d0b361f7c38195ff281a0ebc07f97750f321e6c89688250d0d1f7e2cd900910d221cc89688071dae235c703478d8b361e3438195ff281a03fc85683710f2206cc5ea478da0120dc4334886911da44b429f8ed71bed1c9e03787272f221b7460a8c0913d6306a36ed0091e0a42b44398489100e235c8a485b919122dcc36e8c6e8e4f01bc08585990e4e2d848578c130e061634aff84b30a96373460688250e5712442dd47278b3201bc39387032bfe11ac782410b80de042a393cb6f215e31fa18cc005000e26ec18c470180de2b0a353cc9d1649190e6e9859b1dae44b441188d71c5918f66eb80931bb918b62cd85e1071237f441c8b8a8533166c14c88d71c5a178415b8b868533208c412912d0f363b5c31682b7053118b6a058bb488f7235c63f435f9582473455a42e9800a001c7708b3d1ec62b742cd889685cf0e241c78b0a858b126c42d40a184aa032c22880a101190a8e24d935301d203ac0678898852b126c8ea4293819e423a11ad5c500f5034e06780d28453165c48b42238c6214a2100d5830541075e88c86a682f33acc1208fa8826b164434688de81a74c8c1508211126501be1658c4700de034c09a8007073e0dec12794f101a21c9c257855b053a223431680ab02f2465ca6a4179873e0dec12794f12ab60a7431687032be257e48cb801914be44942bf857905d21d142b09730826b0b2c6238f1f01a503e62b095fc81a701bc0bc81350596311c5239471073e034499780f90b2e034c114848904aa4cbc0689210826b05e41658c4700de1634381839f0402034423d84a1026a08d4111929503ae26c42bf90f3052613b451d82e7248a24ccb3687350daa0a548ee42938e6e1cfc36b86fd12b9088e1cf870301a211ec09a84a1046a4cbcafc94e12e4a51649da420182f20b2c623806f0b1a291ca388703073e0344997847b0402075c2bf822314765f34b9383d32a260a8c938868f13de0b14b3694f106be190c0ee8293248e18f419a85391bc9190e1dc8643213a19ec29b8b448cf7491c58e9607166d190e84e85390a863a4470d8bd906170e2ca3f42238596311c0bc85b100de03441cf87030446080494a89b121e6075c250847b0ac20c2c33d93bd12ba423ca898a6b24e240d2185c58124565e3cab042018596311c037839f0e060344111847b2bf20d549699763061626c20bcc17904011836b23882482f30b2c62384f302f1173ebaa8a6921622524aa242e587a6126c22042358b1a0b9417a860d24a6437c27841798596311c11a8178826b16341ef81352096587427843b98b321e320bcc2cb188e01bc23d80d10e060e7c0bc84790596311cafc835525a65d8c4d3830bab0e017cac841798e0611ec2c6817908c60d6c1aa830a82f305e41dc42238b1a0f7c09a91e7255a088c27884b513f111ee2a58e5102c50ee6952874286172a5421b872b2a05088e1ef81352be6589a069d5f124e208a4bcb8a0c80df0b2c62380d3148e51c4068806f000e0e7c2d88223039e27242bc8c3f00a6017c07482a10912) (ReplayFast.packedGroup 6 0x197423d812100de1264173821102422c82108c9030421126656582b915790f5600383d509320c64353821102a6565c768848f16bd12661ea8ac115962b3455e8abb091e0e2ca3343d5800e5e447708b3d12e62c547b18b59155a530ca4b435f96323fa458742c7a2b62ab2151cac127c22b2a149cacd174e2aea108c2b9163106c64bb94b482cb2de4552915b0f4d04861658c4701a600140908145874244fc1bd889506f6093c05980a11dba09ec8b782930051048600280d306f60b2c623824f267e05141658c4701a600141bd824f016609ec32e81210bc206c4997870302ca14bc2a1800905722f6a0d8c12101a600141658c4706f6093c059827b0cf2197413a916f014205142d881b10b2253fc77382a32b8608420d8c5e102ca0ae476f41658bc25edc5e0836711d9048606982cb188e0dec1278005016609d40a28a4702ca4cbc38181210a5e50dc004940d05ea255a0b2c2cb188e05145238642828b0b2c6238a4700de051429c8de3123a10ac47c8367102a315a0a2c2cb188e034c523800506f6093c03780b304f619740a284c1265e059415c93f509862da42488f8e828b034c00282cb188e0dec12780b304f619e48b780a10b6205140d8859129fe3b9c47782a30423294c4ab856f019e1ddc23f903d0e8608444e141b185720596002806f0d0e05920a2c2cb188e291c0378c5c8243166cbdb85b910022ed2069c0d302420014003806f0596311c16381450d4252a40d8852f0a6e05a49ec857f28f20d7c7c68153078e2c320d8c121000a06c21afcac1156a2a1c54d41458596311c5238121000a01bc0a2835f06320f545718b1b0f4a47321eac121000a565c588435f86be2b34ad18aba828b001c7708b3d16b205145924363967a473456e42c7824200140d88bdd295106c600394e3058d051656e83631629048606982cb188e05140904135958e14dc55f4121824201bc1658c47148e04d49978b4b15862c845548b11028e2b6209ac1b10596311c090813508820f541518f1311451106a2189bc87ab0b2c6238a47036216c409a866b00de04840df83d50a6224821eacaad15ba051c58a41bf958a14c45634135836214bc06982cb188e18b409a8a6101a60b2c6238a47036214bc31681352f4e4ffc29081211f9a0d9c2cd8b0d2a763bac3a885bb0cba12242a283e70c0a1b44347867a826b16441be87770c8e12640df813507da11041ea903913de1b32316c5210b3606c41658c47148e04843168b532e822cac5738b1a8c5b0b2c62381b10242291c590862d0cda14f43318ada8cdb2b545868147154d18b61658c4701a6048452381b116423ae4297866d0c5a2b6a336c62d0cc72aac0a38b128c5b126432382cb188e18b4368865d2d8a1fc4434462d8b361a3c9e296071dca3a72290c1210e0106c606982cb188e05141658c4700de291c0d882290242115c290862d165618f61598ae28c5b16e441291310d4e0d9cb62956b1dd617ec58a82638b72208c8968825072e46eca34944b2c56296c32586190e1613fc3ff92b3010211320d8c12101a60b2c6238a4700de27fc290859b05ce16e417788252262098c5958ae316360d9c0d8928684c7166c2dc882522620b9c27a8b2106ce5b14ab58eeb14b6098a290cab505662af2151c0a1105202c452980cf058906c6b62830f26e105161d086a1247e542c390895d292a219c32086ce8243034c0a2853f0a42048499781b10b3652220d8c53f0a7201bc1658c471252313c33183670c79048629081450a8614fc29c852f01a60b2c62383670362166c2f0838910a62eec38181212a720a8c5ec41b18a8614fc29c806f0596311c31686630cda2dcc6378c51070a0ccc4dc8f5128321f74375865d0f3606c2336c52f20de1c646394663991e27fc644462d80de14e429f85430c5a14bc1658c470c7a313c38181210cc631bc151c0a10545198ea06871901fe2dac19e89be8c7b0e2c2cc833313723d44a0c96070fb617ec325887713324e62316c9311252233c81289188a43051429f847b0a424cbc716452180de11ec0a285390a7e150c261852f01a60b2c623862d0c7a14846ee89ff1bad14862a1853f0a7214bc0a48ed71da21e9c24491312a5a148231ecbcb20de2f42290ce3d0d421482316c47b028a14e429f854300de130c3aa862d1baa2ed431e90251b9d18b623d81450a7214fc2a180d300de130c29781491dae3b4490b87a709121a3c89885212a5a2f0c5e5452197925e9ca6594468987317c62c871918c10516290859b028a0e2426142638bf641548dd86190db6192c41d41458a4211ec069806f0596311cbdb81451bba1a848db8be71bad0516290859b0b7220948988823225a5edc23d8397012646eca34962b0c320514131932f1986271c6ea83712f46198c4764263859644c43cd8cc3176a0ba491e8263288d1486290847b01a601bc1658c470c5a321c91f901f0e6e0cf47f5462d98ce27fc4c88c608a4311ec037866d18b90ba630c913125061b6c8988373288e4a0c52d87cf0bf6192c3b940d380de034c00282e90a422cfc56591a710d244b4a5a8dfc8a4301bc069847b000a0ba42cb80070a422dc41b382b72579148675c8f3515ae0adc58f447b8596291c62340d39472034a14cc2b71ba5042e1cb838f1635034e03780d302160a645658ae115622ca41b88577225a))) (q (ReplayFast.packedGroup 6 0xc1c4b28d0903521c241a1830119d214dc682877719963baca9d85bb0e9e1d4424586eb0cba33cc1878746860f0b2c03781710502018c048811103c214bc1c4859b1dca094c419853d22365cd41948d03290e1c2418a8301198904462cd806f2776338c66d83971dca094ca438a712c561c240a18343198652d466e85592b620c048c9410580c601bc0828b8b27760f02082c0910b36018c14082cb00de05c41b9810503c20444684870d1a0d044629783890b363b94419853d05ce5cd441283290b76044468a8ced290e1c2418041118d821aeca23875b172601e4677410586e602442cd8063050201bc9dd8ce319c2254c66d87910eda094c0da8111020a0baa048c06300de02449dd8307170e2e041c489ff247e2e245bf87090bc50c1e165806f27760e841408171060e07842978343247e542c83a872112660bf2183c59b19b6094c4ff85f519b902460318b8500c60a04165806f02e202440f08cfb00de0d0c29783890b36094c298853d2236050c17388250b760f546868ceb0d8201e45c9944685cf0dcc3cd91312b0206ca0f0c38906e6166c2dc93fb05de20943cd8a5b2686060a048c06300de4eec66c4063806202445b7809100c600c40f08309282e16e20f0c1e10122018c018806f068627fc11485b9104a1e6c898977505ce03fc375830705f90786018809100de4eec62e82b719090246031806f0b3616e4412913103c202441b897a30ea2473437585fb27760d0c159865d0b3616e44118877225a2f14250831917a20e5ca34962b04c629c43848143179656c4a84919286331a84369409180c60242184c82522621e6c29542fd874225fa14cc3430eee156439191b70d4a1a8c514929f2c321d1a0f0c0630b3616e4412913100de402404893bb05662f3a048c3710b3616e4412879b226227843a840638062018c5b7809100c600c463f8a870a5e01bc298853d27760a640f082b318b1078603793bb03c25e446308833004231420f0c06f00f2129c3239559277641a41f681e1282e316c5738c4a85331a844ff83c718dd0246031806f277600c462e82b71135018e0318be90532024403185310a7a0c2417e8bd4861f190431d92d313de1fda17ec06f0a5e0bf45ff8647094e01e4224837122f6535c3f542fd8c8e129c03c844b08920d0c83483ed03c24b748bb882a853301bc1a1809100c614bc1b893bb05320adc6018dfd2a76196cbd14299875e2f3a048c06305fa0c64037834301220adc1af40918a5e34745fb80d50a622ff2031c2990122018c1598a87148e0b2c037834306de166c29781711c7a280c7118397094206a438483011c3214dc71b8dd5061e1e9c3cd91312f425dd49419447011e03fc375865d1ed10c3e0d48709072e166cb15944b0286012c0a7852911e6464c538430180f21d145c9939a8353486499e8d6f290d018e543806f0b3614bc298853d1dca094c1598a4700c6386c70f8119a90e58ac53887092691018e52383430c8e01e49cb83011c863894b158a710142050c031811903510c0603c8647272e291c83483ed03c238acb158a710286088a0f0c0a107ae00a2078c4a7060102460378299074214bc5438091068627fca85923f20ea1c8443389330cea39cc6f697b90aed024654382cb00de4eec1d081710a6214f404889ff2a1638942ba8e1a8123166c419825306de0e242bb911b0752072c02580f1017e21cc53c877d048e1f3c0f0830f01210a6618c8441053238b415b8ea1028e381214cc06f068614bc29e859b08f6455c15b82991c2e0e3c694447b856638ca078c36f2506511c376825f01e1110618c859b0a5e01bc1af82b70aee44b488d814307aa110474d94b51c09110629888330042382a1eac3430e4646dc06a85290d4a0fd40d5435f80de0d0c2978e2d0a6214f470b80d51c5d0c669dd806e8613291c5e342fd93fe536a06ac7770e4646dc06a8a2885d758ac3b8944a85cf4a0cbd18b60858f4554bd142a382a62362149c04126e9090e8bb91b10c4e1122111d177044646c2115d42f0d9d06360b7818d00be1dea02cc0592c1108462cd9416831b4834ac8805f02de46c400892c6806301bc0df8343230e056c0ab839f01a200c40d68129136100c603781bf0686461c06881931d9a00c439c818d20bd00c67f58031048640cc3999026837f461c0ad815701a20e7c03989b0831b0bf417592e701c100c67bc8feb20620c2436d822b24a63f7c7fd91770062100c8054165832e48ba069d413176d01be09080d306f60b2c623824f00de11ec0b2933f175a001cbc8818d265e479432e81bf05ce1a9ca0c83670ea221a4439912d10ee201c88d85b92536521c22041bf800e3b8455e81bf0525063606982cb188e05945d6806f049e0dec99f80072f2211ec09082110d4e0a8c09080d30596311c0b28bad049e0dec99f800700de084423d86a705ce0c64bc88b1515462c6c001966503190a8e1bd8d9b155a0cc470a4211800e5e445608ee1159a2aeca0e8a9a82cb11ec06982cb188e04841bd806f04220514003926129c616ec4118825225a059434188830bca1a8c46d4165a262001c16381650546446ca5a835f1db1084623d80d30596311c090837b049e01bc108800707aa5e44057868304f61794327865d29f60e0c24c83190d4e0d9ca0c8f35294d084606982cb188e0dec12780b304f6) (q (ReplayFast.packedGroup 6 0x83627a82a904c1079e359839506da115c15e8715262621ec43e91310f961d443a786f30dde079c52d87b7049619cc41e876b041a0cb418f42378a8a1d5c16185c90062064c07e836d06c615142f18597057a4c4c43d9131046e4a0c3a886eb0cba46e42fa853710a20cb4b0045f599ce0edc68045e38b2e13d4a69887b10fe44c440387510e9e197437591b917de0ebc804954d170515161b182c30062064c07e93471a5a126469e436385861594018819301fa0d8c2a293470bc637741548cd28bc738d41c6859706560aa4a7592870a6e33ba2a2c5c917e114ae195939e86c700c41618d69032716344e49187037e02841b1858102b6055c51e819311320f7c89e804882375014a0383570235130e259899e88b3165c6ff8de10a6e0edc6fe43639392461c050857f02b6055c23442c385860d8c22c922f02ae4a644698123074616b4ad388490476130c1568e2c89870b0c18b8d6108b30d8c16196b308b2287c2618d630a13544471744c386c648bc22c80fd02864e54434880b2a6e519222cc4f306c511062bf8f0886c70b0c472844119f63a141618363088217247458459098621a222cd1cd268e388a220c3630586239422093471c5d11061b182c3088211646e9837926c5116629884590e2a5ea222cd3471c69110616183171a5a0d8c16183171a7a0de41cd89691ad2203c0a1850924fe048c469436385860d8c18b82ad19450d8e161836305520c5c4728d6286c70aa418b85c91ad235546c48d2c862f27248c380d10af216040ad815710923d3c835802886230e2c1b28823104a20b443b879b0fc64b8c0da802306224622176c38707162e82161c2c306c60c5c1d39299019248bc51e8073143e0bb42954317862e0d8c1618e2d09e603f422c86f1194a34bc2208d5688b313cc4a094e71ac10d8e16184f301fa5a4418bc2c309e60d8c5cb42c385860c5c22c93470a8a38b407e8e8b0ba20cac6fb45d18b3250141c1835702ba501c4df87a901fe14bc9e683d70349151607e8e2d0a8a34141548d6a8a8b3a2c6fb8499a626448c471445985862fa218bc2c300623cc40df918701a20ee40a183171b6203a40708489011e16ec8ba896088830e141959492862f2eac5fc8bbb17e60af419691f285870c5c07e969105850f5e03988d285874d1c5e3831705860ab45bd42c3862e0aa4161435f938a04ca18bcf31037e03441dc83d7062e0d7c22c849901d2594c2449402862f0f5c8c3815702b63cc406881bf062e11042a2847b2ca61e6c3ee88e31bf1151609988250f365d6c07043d79e6203440df83d68a5716c47998e2c8a4309241c682d0898721dc9898df68933526c23dc0311b65116629884ad099e14c4a4d83b9006203f40df918701a2050c074848908b2203c6c14459806233049f18dae8883110471a847b006211647108cd914da374c3d08d3c88f73cc4717445981fa3cc46c944418062363c08984ad0a62165c2208e2119b2116498f44418b6a20947108cd90f364c7a1ebcbeb2a0e14c407484890b6a208c43b85d117e10bb69179299019228f4039835f103200c41a282ec87ab044c17f4363854e2e121afc1bf230e03440ad8157062f226407042ff8a62242a161c2b316f509b629889e684c7165c71742619ba638bc0f3c2372b39077e3f6831727223a3a077d04b29c24ed490880531d95018e0038005104a44c41b180ef00c506c6056849b00ea038a0d4c5430a6e2c920d1d0091c8106362458c74824b1154a9240ef9046209443b9131220a4c4ca9a406396be2b8c8b9953e80630bfc1658031014e03bc03180fd05523172077c063059600c407e80a705fe403c6054063859601bc031812506fa00c40538393068605040c6824901de14bc29b853128de4efc4f4976f011e09b403c8e4c831b018c165806f068600c40a0818d0a5e14dc298946f2ede01e4674418d859600c40538393031a0502077c2cb00de018c092837d0062029c1c9834305de050c9df92af013a02a40d182c32075018e03180ef035203bc03182cb0062029c1c9814105de054c1548dd281df01bc9e880ee83530b2c01881410a62029c154806f03ce38b20aac8ed0cde098a077c2cb00620504053806305fe03bc298806f03ce0aa40ef40ef87260bbc0a982a91bba03bc5da4063859600c4053839300de0d0c0a0859709ea05c403181a909a24d1c0d885370a6205546748b8706ce57541af826083630e4c0c641a980c60b2c01880a7028201bc08881a903ce14c42cb84f502aa332c0d88d0683530e4c177815319a20ac46614111a7a201ba031c2cb0062050427a80a700de0bfc08881e7072613d40d48063078a334a17fd34700dd077e17f8dd4835313d40ef81a886bf21a4439912d0efa0d7a1e0c79b03050ebe2488bd486bf07240c1d12d03963bc40c143159046209489691312012376ca5a8e40861f40246fe403180de079c01841a3835a068c297973285ff0e3cacb815305fe38f20c6c2ef02a63322031d59702a606a4177403180de00c40318343024a0df49df897d013a02a43ec82c314fe01b40c681a2861344b4183d4b51ba5077e2989597199506a668485311a1d055666d853119b90446bc18ce2820b0e240aa81df0ba50246420915280c7018c0488031182102460318b85020a02442cd806305020b2c037817106e604441c481e10a5e) (ReplayFast.packedGroup 6 0x2362353c5372a22358a343c59b0cf73f142dc46798a6e36ca33ac25d006249521b1c03117aa40745d483630a6e2faa339c2a904b9190e00584a10c860c52331c14311b1155e2cd853707760cdc6ce44cd9f8a0092190c0d32e1d0c560058315099a1284190879b0fba00c41b29425066e32dc6dc81471b0513360058031062a097e94b838900622ea45c28bb911c60af419587dd0f6e097ca0c44c39dd616ea18ac4a101a600c427583210f361f74175cc3b11c6313208ac54d046d002e0058e33022a130c00583150aad04560058e330016336408a84c3001617442ab852f0b36133208ac457022a130c00585570bc60bac71945e38b3616e4412879b0062254c6588c9f12c25eac1c9802d284e0bbc06092c8812b166c2dc92790129045600581151c651416297853729d6387208ac5570986002c08a831599b2166c2828e20822b002c08a8cd8836714dc66a41158366155c261800b0ba20c5408a85e2899b53ac26645e39c5e14bc29b94eb1c2d0c56050852f050200c42f183150a6e53ac1b78d8f1c3e1db48048791247a00b408185bd10d1178e2cd8237099b53947824315a9d6166c7218e1b012a1caa0d9c5570986166c00585b9104a1e6c0d9831519c2507c71443158366130c2cd800b0062133466b8887196106ce0d984c30b3616e400585d10bc6338408a83148bc7155c261800b05d6254c3c58cc285d713342614095904644b4b1588250f360dbcbba97a1012a198a0d9c00b09860a042ab82eb0b3616e40189297104a1e6c91e81b3005a44c44118d8f020640242f142eb8b3616e4412879b104644b40188d97141639244b097ab021e040c175466381da16f22f1cce30b7b44b41cb8ef105d5155e0058bc68a43034c62e44c381a63174005c4c31a02002c26185208a8b28c43ee45218552359a284c25d1afa041469a44c380160adc26144db856216ec7e2825c89870ac4651446b85622e5a005c5210ba20ae400584651a02130c2ab84db08d60d941c4859b06562364a498143272639ea26dc557050237f41c4832b020a524c74144c3806213945d1846b950e37ca1ddc3650775002e23282b90a42002c2e8846b0986045474744c38aae14bca758ba30a6e379a235c55705023a5c0828dfc88cb0ae45f743bb91b213f493d423780f20f4c24d961308860fb44c24115896643b2005c1150ba20eec2cd85b9104a20b43cd87e3001611948ef8337006208dc65f446588ca178a005c00b0777034c018850909860eec60c8c7b283e1e6c3ee88e318a90eee06982b7181e123ca5d85bc822b04541dd400b8982002a1ddc0d306260eec08ac4650a89002e2cd85b9104a1e6c1c482ef27f605c415b8465009600c4a1f8947223a5d6401680ed022a01f400543bb8ba2136c06983bb16ee198c63843bb81a60eec23584eb0cc7158ca7543bb8b7a20943cd84db01a6198c5bb8c71223a0eecbac46638b7a45cc33143bb81fe023c2b183ba89b7136c069889a89b7034c33190ad0b2e136ca0b466381a630422e8c5d10cc638b2337d12d10ee19b68a8962a8cc717445e380310cb75a446c745d18bea0acc2e88031196d04161b288e3020a1f6a321ca7904ae18b635093af063218044ce452b86ca0af429543638712166c1b142a386560a8a2fac2b31709178e018943e8ba35a4467d4557806236da2a2c03109cb0acc272452181a62272284cc43056e301a261c0d316ee2db426193b089b74f9c64043138626136a275c0d316dd139615c8cbe8987034c41291310aad11961c4859b06c20d8e19b81e48643231cbac431f89ca04fa188d54b23010bde2c6858508a211a2168c2bd065647ca161c565024e163c90784eb0dfe5dfa14bd65b1489092e1b4838b10c6291207ac29701ea460208dc12b07be424a069c0d3245e4a640648a3d00e60b0c18b90c7006216c408d8f332871046e069922f2532032451e8073074616b4ad382c3130a055c44c83df02360122106c53711e1046e4c28a7505ee424a069c0d30496046c1618317218e37bc4d58ccc81a7034c106824b02360b441888deb063e4d1c661431f81fa4d1c536895f1a4d0c4608d824b041a034c1888a8719910c4669582a9198d0b466698a871be9034e125811b0586431c5e080d3269621a2125c2c3062e046c125820d01fa431c5f5831f072216641b682bd05a233d4653934719ba000cb5c898a85a30e4407e831106420b4412493471a810c869a38e24863f343c73e85211aed092e9a3824b01fa0c84989887b063e0af41c8888b01fa046c9a38cd72d6a34ea190c24b01fa0c7c08d82c3218e2fc49a38ce31c5614846a3424b84960c7c9be8e34863f165c08d82c3218e083407e849906560af41c28367063e238c9cf92c120ca1f8467c84652e350c7e5c682a917410836161811b04190c5ea0380cd019226140ae854d206e130a188c3910b320cac2e882a92582524c188808f1ab216ec06881bf141909860138dc68497092c15e931310fa1f2c38a8391230e050c19683208497046c16180fd041b0e7c4e4918701a20c5c0df857f0af2056c0ab820c846f0adca0f8dac841b1594070928b001e26c20f3c7dd11c5046e10682c303ce159408d93470a11083616185650236079c01881931ac5046e261849b0235079e01882c3032603f41b18545046e4d1c0f3820d1991076e2b2807903b5)))) (q (q (ReplayFast.packedGroup 6 0x38446a80e681eb017422140778aca16a4259939302b2057c17b40498aca04ac1ef811b00920c4407a80768ef7191c5eb40d58aaa0352264ca0509911de600389728ee7163488942398b3a08e22b1c0170ac51a4ea3a869283f712840fd47718a5e3bca3b5d3df26ed1d6e93086a88eaf02ac76e427d89ea09f23a3c59b1d49167e2cd859e8e2f05c438b472b8bb6272a393c25d1a451c6612d800a824305c4090470d8596311a0a0c2cb0281029e16580a6851f05c4147400582e200121e2c38707891c2e1c687ae8e070d9452b4563803e3d3a16fc78f01f908de03c856307a608dc22192650895025680482df01291c0606e92708de30a9c12e46dd854e2d8a106c5970419198e1b586628d2b277c4f3466382260632306c60d04d2410a306cf3920b114ae34a81ac86c71bd433881ed226d0b7e3378868831b166c30685b880174d1c00540d3891203aa005c00b06c63362005c363031a002c06986931c5a14ac1b18031239a21bc3e082de81a7198c295836301a600c433a91cd125a21a4245912d0e02386c62c94b51b9d1a5e32393a28ceb165c2cd8c608cc714ac1b180d30cc631942cd93ab1259198e247938112590b7e6c786f505be374a321c397284e13f499e42df86d207b416f452b86c60634710436380160d8c2cd82b30062190c33186750d2e1b743788ccb0a56238a378c07900621bc425386472ab258941f683eb240246c411746f186ce3cd4376c6f513e237f234bc6750cc6190c005836305660634161869719d21bd44f88cc48d2f0d9c2cd848b0b7620b43f18337284919d601882b3196d198e321800b056606340188cb50cc61b7467986f513e2331a331c031031a0acc65a83630b36002c1618ce50d2e33ca321c36700160d8c2cd82b30dda1bc4321856d0cc619d468286f513e23332331c079024e27340d283290cc519d61b383630b360acc37686f105461c2a321c2b306c61bb4378859b0c8633ac24585bb105a1f8c4718ccc8c87002c15983630dda1bc41b383890b360a8c32181270aca19d429b8cc48c8700c42cd87030916190c2dd470b86be332a381c35f19d11bc601883670b3632ec79a8cbf0de232cc380c079094e191caac9625240245dc11746f180620e2429b82ef02a632ba376c03106ce0d8c2cd82b3031a32d467a82a3198d1b7609393f70dba493c1ed809d01691b76093854d0966447c92781a7034a0d4c04e806d120d1b362458a4a8997132c8e642c3824e12cc161924e89d716642754697a72a14f43bc4693824e15349fb924f0082027454780b5206d19e6646835f188519d617781e50286416a339c74f0dea38ea326c64d0d2e1ef4425452b8a561f72321c8250a5744c465b939519f5148674586f51b7113ae1c581e485bf0cb416f418d801651d40c680d3270202c40188e2d1b1e4e5443988070b7214f40be8e1686275394719418d801651741aa89e9022e5b2405894750b22034c0c68389062602fc4738f6b091205f4075806d2716035a189c86509d50636005947501a600c40c68c0718261bd44f88c08831b002ca2e835513d2045cb6480b100620c4c250818d26ee239cb6786728627034c00589e9022e5b2405883130142239c275c02900da03820c6c8652076038a065c3cf184d002e00584eb0ce9002e29084eb00161a4c065818d0cf233620c6c6dd019700c4275852b0016148434992970c860634275852b00161484349858d094202fc06580cf130a38d41cb944b284e1e9c297879b247a023c8ac83df005212dc6e646938a4213ac295818d017e00c436686932d2238b2366c03109d614ac0c680bf252e1b3435386dd862a002a366c031072e512ca1387a7225a1e6c898923d0d9a594c66d96832bc21d42366c2e71b211a9e71e96911b311a4e2cd8d9104ba094ca9746878b363dac2dd8393104a1e6c2f145f589122494a7245e384ba594c69f452189d614822e8d0f12176119c79b452b978e13ae2fa818d06c6166c05f838903961e9c89687db09d600c44bc8cb689d70e242cd80bf039607dc3d3436f8a6e07921b1c0d30566304218ac4a10d4248fc38e869283b701e488a41b3870a14aa0c6c18d0cea13ac1b1836f031a002c2e88457062a076c80e867919ba06cc2f1467980624a5c260817103b6407433c8d3d1ba638bc1c98249069f0af41a794b48cf300c412e8d8b0cf247ba18ac36f00160c542e8436f831a0dbc33ad2a31c410dbe27580d30ba2002c0c6836f18ba00c494b864383b6163422b80d327ea38d469e8cd91c2e09243218e2f1ba6174c3cc886912090dbe0c6800b0ba20d8c2758cd906de163422b80d327ea076c71a8e170c8638bc518887b0f4e29c4a4391930e1256c41cb95688c8714dc0aa44eb831a2f1a1b1c0d3031a3172190d719051a5da20c6c18d055a0acc651418d801617440c6831594f2095c125425f89163672125c6a10aca4f642bf8579133a1904a0d86ce831b002c5118315031a166c125825f064233c47e285bb0916339a190ca87050239c40828dea84bf00c465b8031150e36bc0a38d8084970c540c6803104bd0636069803109d60c846089417049606345438c68849716ec412882d0fc6092a190cc07150e30e2125c79b2eb24474a0f824b18f90c5600585d100620c5494b864303b60c841b18675203a1a1c3538e5517463782360cfcb232a) (q (ReplayFast.packedGroup 6 0x4ae1b28c75190a484c33393e11e6a21cc2b9821104521df41e691b7223a0f2450d89ac814f002c010878f02363174069800b00421e3c12780a700f21a5c0958c7f2d2230ec0bec37b29465702095c0d3001600843c7951f014e191c2b68211025605f40ef800310ee321c61d92e306861c248d641df81a6002c3c78c3906f6456c30b8c4a82fb034c005878f18ea3134ac581e68257191c2b680d30016547c3c785bb2f662094095842b0f79029e069800b0f1e547c10887eb0b762094053915b06f630ecb4887bd0716323a053c0d300931e6c88e80ff2262002c2b296f725064694a5f40218042029c024817d18b9012600582df253248bc50f83a3059603240668157147a253403980eb03be086c0248e2d2d22034a131ce1d22da38ea10dc263091248bc51e846d0b6212ac10d83e913ce38b210dc56d130a29d41ed8f730e76424a0efc07301d6122400582df0596034c0ef804904360e1c3de85bb0b2e0a0eb488e8484370a0c41287bd0f360e14b298d2e83bf122400582df0b6212ac10d82b103be0a0e2dd85971ac5077e069836b104a077c89896930ee9086e069800b05be0daca8a849503be202a053c0a718ba029c010817da752309a053c00b014e02cc01080d3035e0b7c165817d063e0ee410d8d3d1c6a002c06981af05be0b2c18f8e171c6620cc1db421b8772002c16f86ad01a63d5c10d902f10a222dc29b845906561ea210dcf5701a60ee41b58d63043634dc6a9832b06dd086e24c8d2c814f008400580a705960b7c10d40a78042029c10dcc5d184e0f3c64382b12ed2484c63d40a780160b7c05380790ada0f5c10d83170dda252c07f83291c5a367c6e9421b87ae034c00582df06d61ab422d85131c5238ac6e88e250d2247d438a82850506445c7ad821b2111144e71a80d3100221ec898944088b7351c69d8d450a9e20021f4c45b1c5d0f5e03c80d300160b7c1b58f5703be202c2cc94c71ad1077e0698825105a1e6c3f1911d075203fc19489a2814f034c0d7800b063e16c425588410772029c0ef88231071077e43b8d3d03be38d2053c00b05be029c069431f8ab2267ca03831f09760f5a053cf570d5a404c42883b9116e11f429b87a9201a0cac2b284591a5d008600583e9004219fc0f184a1258626043b584d10a25008600583e903f2034c01080a706861484078c0f12ba9148662e838703e61b32010c7f707d2002c0fc8c5d001607e406986cd105a14843f1802118651b363f585bb04523d54635901d0d9a31fa290c82d0fc6238c60f84e7870e1ef2078c0790d2e139c07843e987d2002c16582df014e0ab462e43e980164f7c2908c5d00161fb403c86970ada191c25380eb100602ac1f447ed902a01cc3f685591051205600580d3035e0c7c3f6c2bf0fda205441cc5b51067385c29b8e2e902b208c43b8814863f15644cf9405280e16ac18b86ed0af6160c25d835106b2033418f894d2d95205671a8801920238ba290c5210fef01e4323941522f21872290c0d30a42084440045219eae034c00582df0fee01cc3de88150b320ee46ff83170a4227c240ac00b05be16ec2dc852f102a20a64cf94c5280d20564078e5b1caa12646f0480f804a122c73547f780160b7c06987f70f7a202c2cc8e5b1ce21b34745480b81a6002c2dd85b9091214bc07480eb0192023c0558a3d2e464b023fbc00b05be034c2b283170772200c24487f6900703a407580c9019a02ac51e906c900330ec3f587630fef1ef42dd47eb98ea122c63547df87120cdc38147d9ac8653023e5cd8d29691ef61b588252d1620b23d7cdb70562363a3d2c18d1f820bba3d0d38510621e369508d3c8ddb05740d243c187821f7234ac9930f1635fa17bc59912c504aeaa18c4481a7002c0958943015e255407580e1091202fc06982f71ed60e4c1c78d491a4d149e39185590a4e249a17bc0d3001604ac0518d4918b9034e005812b06fe51748c580af0372034c4a180eb094e1dbc07080bf091251dc05197191ff60bdc61c8c37079630f217bc00b0256028c057918b01a6250c07584a70912038405f971905ee31b45048c4885ef002c09580af06fe06e44a180eb091203fc17b800b0256250c05780eb0912038405f97190146462c63f4639a2ee5642261c395117d0c4633f81e30ed63ef405984a1023646bc8f880e701d611449a6412ba68e2f1c00580d30256547c18841f98dc24a6491780cd019219f40ab8a3d129a07e2221d1db11d10fa61f490390bb617748ff412b82564d1c5e38311855a2e5a095c0d3025601e4323941522ee1872095cbd5268e2f1c06995070016046c5ef848b17e2110c5dc83670985046e33f81e30ed602cc96240d3a68e002c23280a3015e51dc1bf81b92316448407f80d3023604ac71d83111b2d04ae2cd8d8f110e388208dcc3518ca316c9c0888681a7119400580af22422554a3b89430256046c6db8d6701a618e208dc5b10d2a123cb8c80bf02351a561588d5482571194005918b28ee028c0958c430dda3232095c00b015e0dfc0dc80ff12aa028c1ef82b10016462c095446588ca2f1a31cc3890b360d84b8c85bb050a209441687b722621f8cab582cf284914f624494908887002c3c78b6e83eb0d9c2cd81f50c7245f21efc2b104b90c466fe832d1b3d0bde29e8694825730a49ca86f510de1f042e18c1e8237) (ReplayFast.packedGroup 6 0x4d846df4091812203b427a81410562076a048c09104b9045610781fa820b008438c80d3005a012c22b800b00021224059856500ee0dbc05c81e701db0ac41c48e591d1e00943de81f30f5d02e62448f7d03bd00061c483650b360002025c00b0096547c0c1800b0096547c1d0824f0b36034c2d897190b7602fc4118825105a44b43cd87e322365d6488e91df0286023c07f8329017212ac027d27101c9012e069800b0096013c0768389020a097c0a081f3026600947294105ad22394c2458e6881235a446b0404f809604540258489062e03c4268804b0712034c1b2859b04be40743de880f055a1b02025c59b01a616ec0b882ad0095012612e81131ac100b6010838901a6166c0e1800b02e216c4024802d05020244059811b020a122418b804f00f215b438180e5017e072c3d3879b223a03fc05c817d04a625dcb2d8dbe82fb02cc03c80e5019e02843ab92c5005202d407d85af064a5022027c00b02e2034c140810509120c5c08d80a101660e242cd804b0b7214bc0be806d00e6255c01486eb0d5e2804240868103c241a452c804f0572207a0f0c85f238e1c1a0bec3170712166c06980e5172602fc94181cb0dd6094c4bb89951cbd04162cd804b0b750246005802d049e012401083890b36034c04880790e060ca408285bb03061a5c0be800b012201e4010856d01a60e2438183290b3604142dd80490912060ca0a869725ba16c40d785930c8e0c045c9862f07f25b1405c865d2e0a1b4413c8a8122fd060e15c8298820b208c412912d0f36446c88e814301fe02e2048c02d009200842d880910016034c07a8489020a528c0c1877713de42820c1c389038607cc4079062820b03d4069825f020a5a4474585590b361fc40018e68820b03d412f859b01a606bc08285b9101e2334b48833707763972082c17101a60a04025c8250f364474411912d223644c41c483650b361ef4941804b098e060a07ac0d30b3616ec41687e323be0ca4412879b223a03fc411912d2236050c1408171034e14bc025c3890f7a0782016c0490042002c025802d0912041403c856d041e012c0168489001602cc1c480d306ca166c18b80e50f4a02fc0e587a70b3603d2107c079016619fc323941501ca1b4402e929d09ea05049ef410580420124025802d0912002c05980d303f64fbc08241db9d125a446db41058712166c0e593fb0f4e03d617389771d1100b622b838901a60d942cd871900035c642dd8823104a44b43cd911b2eb2447403e802d28561e0452d80008097041403c804b01ea122408a83170c8e563cac8410581a6012c27a814101ea097c1568d2d020a35a207ac59b01a616ec41687e301ea477a025c04b0912076c18b820f00f215b437b420f8016012c06982cf04be050440e85370a62394a0edc04b022b2104076c07904e2034a025c0d30b36002c0b897190b76208c412912d0f36446cbac911d009601f4076802d1f8a09741908e91111e2a2c6dc40f5866e0ab412e40b980f25522024c0210016159405c84b303b6093c02480b3140a4f7c0508115063e122418b80f500da01cc4ab8469130a4b2c05a93cd06a609d207ac0a1096603940678469130a46f2024c0b900420bac07a829905d6122418b804900f2191c31c94148093132402482ea83b702e427a80d306ca0084005814103b616349ef86ad1222290410782c1046e0ca42a29424846f1ab42b287490e8a1be4526863f0c4e189472c8509076a1014805420f81a6166c10785ba83b7008405c81db00f213d40a080d3046e1f7c16f42378aca01e41668489062e1bda0edc2cd09ea0504024c04901a502e6010800b0172184407a80b30582028418f848909220e140ed823705890e160fa8e5a863f002c2b280d30b3616ec02388248583002c07a80b30d66159406982c10912124418f81e780f2079a18fc8511b3a262c72d42c18b36136a07ac2cd091e07d473840b98042002c05c80b301ea02841758489058201e411b80e4858316c40e185af0016184408d80a114b2002c1758489062e159406989570dfe0b043d887df1b450b06059858d00da01cc4c2820322b209e423982c081eb002c05c80b3004215941758489063e01e41e981db01ea039218fc02105d6122405c802100160c7c12e836f0c2241321b7c58d016619fc9ef91af0b06230a18fc0d300160b2c9ef8e59099a3a3a05cc02105d60a642448317063e01e432380b928290c7e06991db0093012419b825f84be369a024c365284a01243ee43178712034c1b2859b06525c4c9f892c085d715942cd80d30b76208c412882d225a1e6c3f1911b223a44cc8ef42dfa09a0972167c2cb0b363f142dc880f1caa155c72d42cd8b36034c2dd8823104a20b4896879b0fc6446c88e91df028603fc194861300910a66069884100f20e2438183311bf909c615687df04b9086e03c849b03cf0f4c0048295090228fc37c865083bf51446b3412ba54238d2053c365014e130c3cc88692cb24472053c2cd059e54a2010c00b00421e3c62e80a7001600843c780d30256077c63f969118760dec8ad86171899077e00580d30f1e1594a758793008e1f7441285bb0422051417540478b1a02cc3cd913122b65bdc6e68271008e211a095c0d306ca029c00580210f1e04ac63a8c8518fe3edc3338f3518761314108822906f60a64047951b1129))) (q (ReplayFast.packedGroup 6 0xa8c02340498092000c0028b4a809f565c0fa8b188093000c00294a90042565c023c00500062c42010c003000a2b0c023800300de001c00294e30042039405e875b2d6616ec031882515422c049358b088043011c1cd87c5008e000c002802100de001c02496e1245e0ecca31904b09a61cc40fe920a8093000c0028021009212f4023c003000a2b0c001806f000a2c0c03f8047139215e49819187028613cc069404780060014010807f000e04143bc8047009e0d7c5914047800600140828779014e011c8804105814e000c002937915dd029e03f9709020901fe00180051586000c0378007000a01fc0538afd15422c245808b0506ca4db2053c003000a04cc58f80a70ef104ce0018007000a538c09982b9167d04ce4438b48814f0c8c594407f8006001403f80a700de2c0a053c1330006001405380051a3104ce00180050ab6243c3478b21000a2aa4076c98b169501fe001800500fe0082053cb1f15a62a1c552407f8266000c053807f01da122408acddf0dc103b6003800529c616ec31484e71641029e0018007000a538c07685bb15522bbc59c8b211696562c05387dd004503b6412882d0fc603b408a8b2b09ce2aca08ac36d15520a5c59040ed905a1f8c412836d15d22a7c14b8af880c7000c002875b000e538c07684f320f2018c0168b490b6a14c415a8ada81db000c0038005073616c40769299245e0324066817d022a0e6c1bb949f2a8105f62c985ad08aa23fa0a0c003158504565a280050eb6001ca71814117ba04520a0c00504da2cea082c003000a001c5a28003000a0084082813380060014617411593ce4f8c56d41058006001483b80f581fe0bfc5a140bda156000c00280bd148e2c0a05ec9c90af215fc8c380d10006001c2d882cb240a41e482594e1017a484407084ab086a10f2077cb5716522d7c1688dfc81db000c002839b000e03b407a89db01de21ec5ab88c122625a4a07ac005055e2d7a077c003000a276c43d913101de0ddc1d5832901ea2634b498d17161d03d60028b4881df00144ed8fdb10f503b6001807e81cb000c21280072156461c06880ee81a7000c002800701a62cf45a08b1f05a22c3a069c003000a001c04891cd10d221dc06991010ef1034e0018005000e0acc04840c3961a4c4c59b409195c62b7456982d115a101fe0028aee809f163c91792990b5a0e8ca7080cd11fe1a1496d91d68097033493f805301d10126002800315522bbc5a58003000a0e5459c895f15b1011e8aa970a805b001c0028b4480431c3407e8ab880074d1c000c02d0016000c00080d30042011c059804900f2126c07280bf0096051432d8e2c809738d42cd944b04a638b2024c00b0006011c08d802d000200842cd80d30e320c4c2dd88250092051470b804b009e11f41738694809f166c2dd882522624a0c3cd948306e6208c5018d911baa0b4c1c78ed102a21f3c7b5807f0ba901262cd85bb104a0124aa186a68093093c2cd85bb05ee51144124047805a002c00180010042166c0698047270a16ec412913106e6456c1bd8a211fd219cc6cb4047805a002c00180010042166c069951f008e01e42b684a70d2e505496e96f710f61e9c41285b907d238d41f6824314e1011e001800b2a3e00b412780010042166c06982bf0b7620948ad835106f60bdc353402d801600b402380b30121011e2b2800b00060004010859b01a6011c9c285bb104a1e6c898915b2dee520c941837b0fb1011e016800b00060004a8f8e3500f2505434b800b0006034c01080490686590c8bb96f710f61e9c538402d8aca002c00180010042166c069802d0236011c41280c28007013c00180010042166c069800b01da126c08a80f50b7238b41f4969104fa196a076c04f00060004010859b01a6002c0fd80ed01eb0dcc41188250f3644c42f1948325060e4c71684c71de2242471940ed862616ea048c5650435013e00580210006013c2c6800101a603b471a807701ea208c184809081eb0004010859b01a616ec2dc85f50a0a3902076c58d0b36374cacb8091018716ec2fa8e32812320945188e2e809f12841b7404980420e5c2b6859b01a60c043849219290e050c43d81ef0c25000e02480790002000c02793850d2e191c96e9034809f034c1b980010042166c38c85bb0d0e208c412912d0f3644c42f1875107260304061865d03923bc44c085d51c65000e02480790002000c0278489270a1a5c32383d91c6a53d44db869d10ce23aa027c0010042166c2dd8823225a38d46e98ed1296a050c9c98e2e8007012403c80010042166c069804f094e191c1b9809101da38849e2958b000634f43d3944b0522174c6e940ed90f6562c710409180160e5c2cd80d30b7620c47b588250d1e02fcb7b86d104e60392027c3970f41012e1318d9680930004010859b01a60afc2dd8823225a00b470b8e2d08fa363c1838140805b00842cd80d300020afc2dd882522621e6c005856506e64a0c3a89483247a1bac32e80ff011e4ac427740018042166c069800b005a012c05980012a3e051407a848900921e9c89687db1046477c2dc852f008e596c17389771b7d01261d0824f0712166c0e580bf009d000638c80d3004200b402584570016000424480b307120d942cd8317020a045404880790ada1c0c07287a5017e072c3d3879b223a0124158965b05ce) (q (ReplayFast.packedGroup 6 0x2b0a088d31502221eb4003411184ea1cbc0888229000e008418a93df1b66086c5cd82a71711086e10d823684eb5b8400542718a72141a136d47101f909ae2cb859916b1098e3cd8960841b0dac16581eb2c865f54106425f8e4656a2129c9270d3228642d486470c820ef429341bba4124bfc0dd424387364bba11bcaf31a625b9c653421b854e2b74666942d1829083e1ab966c841b5904bd541fb865e45a20c5cdfd03162d220f7c70d03f607bc0c58aca840b1c342cb8c5503f62c641c9814b20f9062e29c818a83f72e7c5d88dfd16ee07be19681ee83e714bc48f406992ba01a20f7c39326b9079e1ec927680d31b4c36b869900d10786a5a815306c20cac15e870a83bf12b426741db90da0fcc0c1c05d01c105f61b4836281eb191c25080b1114a0f4c2b091d505ca015c53e915881df1c84adc40ed805a03f4061801b08d5030e010802d01fa006c5f7402d800600b407e8b03000e3c7c018402d800e000c012802d0fde03d44f4402d804a13cc076802d07aa02460018b42805b001c2c68025074616b401084f50006513a012c007000600949d68b21004a001c4f480ff05fe51741a89121275a008427a8003005a073c0a180ef056e0242012c02506da0b2c0108597000603b41ea817d01a227248c3857f0af2060c0719079240a030c56c81db1621030e003800316a62b8c1068b370ac2030a0edd5a32011030e87e96110dd62b5416380c28307461c0a180d1073e2d7c58c82bd07224c4c38a832710f6081c91b87b682fb00941b68021000e000c0be8b2116962bbc4a8887b226240243a88ad90cba0ddc059827b1622091c8fa417d804205560018b4881db000c55440258b2e000c5548025169603b435d86b4804b0d7c0108597000e000c5af8b5107161ef42dc80250a5e53ac59a407f95522d2c1c5968d13b62bba010c021008e055403f8121000e0c549ef825d09261bc4603407f8042011c0aa81210a72001c2cb85b9104644b403f93ad02fa30d44d48d9882fb14e42cb85b9104644b409083672f16311419e84ea80ff008402385390b2e16e441291310f36048400384a102fa2ecc8578373247a4a0ca2393df1b821bac32e8cc111f609ac03f417d8042011c0aa812113d6024c6194155800e011c07e811b006227746c78007008e03f401085390b2e16e4412879b01a212842f98047000e03f4069811b00620acc5be407fa4023f3a023c0210a72001c2cb84f500060b2c1b6807f008e4c5400a85b9104a44c43a8874f0cba259c18a93df24020d1c0b4815512ea3e6416b8faa82ab22ccb87404780fe0db416580210a72001c2508597003616e44118825225a44c43a8865d02aa1b4c35093df008e474c36e8b6082ab01fc00387ad06da008429c85970b722094898874f0dd61d4432e807f0596001c27a80030b621b84320876b068e52b430a874b07ba15ba03fc021113e14e4003859709ea16e441687e302aa4eb403f817d030638d416a88b30566306a0c1c5390b2e16e441687e303124f3a0bec4f5004214e444f85970b7220b43f1815500fe001c9d680931506317203fc0070942000c069804900fe2a0c24b83871ae105561b680210a72165c2dc882522621d4432e800709420554410901e82ab008429c85970b7220b43f1801b000e055408d817d17a20acc5c6417d804214e42cb85b9105a1f8c00d813282ab04cc5e882ed092d04ce5418bc6820b0ce427540e5a6a6229203fc007275a12840018e2d009351741a889e90162440a023cb8f054e2dfa010c00300de2c0c0038047062a00840238003000e4eb403784a127be1eb40248aa915b22c441b682bd276d01261af836d09ea001c0018ac5156e2ad455d8249071a0af43e7882310d20414a3940478006011c5a58007000601bc2508021275a4f7c1b68457014e04cc337879910d21d444f08048808f000c56180070042000c03793df0ed6011a010c00300de2c0c0018b21000e000c037807f27be0c54010859706c2039400189fb156d0416a48813481cb0a8c588407f80062c840108003000e039403f82d50c7a0acc08241338b2e0552082c499000e0b540018ad080ff000c5a5835f000605045a18361000e1284001807f020a522c1e282a9292214dc56a41058006308a072c021000e12842cb800301ca0d7c0828acd15662d4c3eb867a820b165c1c58105026605f43de968d0b7219b4b5783ba82fb000c1598a9c8267046c003410586be165c27a800700062a6c56287bd0b7214bca75813481cb000c03f835f01ca2bc41548ada81cb008403f8763017a03941548597000e000c3de85b9004a14bca758ad481cb000c1548a9c8093001c001948e8043001c25080490041034e06893b28043000c0378007094213d406984f301a227248c380e901ce15e42c08143006a023c0598091004208147e782670989034e06980e380062c82069c07f014e0aa405ec00315dd029e0018ad880ff000c03793df000d018e0188b02808f0ecc27a89dd0fea011c03182a715b1018e5678c9503da477439a90668093001ca2e835113d203fc05884f500060bfc01681cf28b2038a016c5c5168500865528ab305a22a8a003c003005a000c0028b390092001c98a8003000a00842cd8aa90f962c42023caf9054e2b8a003c003000a2c840018007000a2d14001806f000a2c0c010859b06c2) (ReplayFast.packedGroup 6 0x442136c0011d21099e001870d000207941148db90b3600040c487e1100e235c74542298006082e0008b4a83df00040f28db9000600044598b4a83cb08dc0d9c0011c69062e0848f7881830004643404784ba2ba45288d3e806300046b4400b80022fc2002c36d0726166c9c88691087e49e443d887d10fe485c49e84fd09f613dc8988a5b0c86199432f86bd0fa61d3c060844d0dde1ffc105861e80030004002803104da002a018c0051876011c005800700060014018859b27be0614581896b1b05002e005800180620004037400b800a36dc023800528a6002c0c583a101a211e412795f88317000c002818b008e2c0c61d85e11751062e00280072242514c023c0050062363a005c00500061c3407e8c3b00061c34002800b0b360054023836700e325ac6fe4047801600141ef401580062c0a005c0050062000c3868d8e800b002c00a8005062a062a005c015000a002c00d933b0f4621d402383390bc2429c1a696a503d62944a23865d04ce062c05082b92f82306468680711a0d062e0058015008e40a48534047802a002c00d8047006253bc7174047802a002c99d8799225a00540188c5d1dae374a005c015000a06cc050818b008e002c0f281ef17d601c600a8339000a152c259807083df011c00a800b11f22ee20f2c01514a2002c5f441b38016062ca778beb008e005400585970a721c3c5cb418b8316002c5b7418b8016011c1b080150b3625ac5dc40a78a9643f200ac015005a029ca778b44814f00c400040478062002c5e34015802a000c0538007008e0b2c9ef800b168a249c5548b110d325a440d98a9915b5029e0018ac3000600542cd80a72d223f142dc85bb0a5e498c0aac00700062d0ca758b2e814f000c0058aa8802b00c4071400b800e062c0538015008e0c54005833902aa004c07a82291196266c9434155801629440c58007014e0c5402380150b2202c40f2872304fa31fa005c007014e011c00182750316000c00380a7002a0c5416593df02aa002c1548ab682ab062c0018007014e005402382cb09421644058859b07122d1439182a516220d44195848728324a1c4e8918d0cba248a053c0070316029c52881550fde4484a7441558316029c19c800701620b2c0f7801304520a5c004815504e239542a18769250d00261148339000e02c41b088cb092e4a1c3ee852f0a8644c43a786eb0012395214bc18b014e22cc05d889c83df029c528818b03de31fc0538a510316001c2c880b11d0a1c8c13ec33906c2166c1c4942511b2096494387e102861974297880727fa24d42dd41ef94a20b2c45980bb03de19e213ac01316890556058837f291a2d34a5040a78316055403182b7014d079619c83610452232c0f2853f1d0902ee2cb8361000a0ce429c914929fe02ec943882501fe0d343df913105ba1d440f596a883df0adc609418b800e062c0f780138e4616a425995ef0a96148c227845120a2004c4ac862b0ece121a0f7c031209e038a0c5c0070006062c2d683a3245e569c8d589e8831707bc0c54271893642620f7c031008e38ba0c5c18b006207bc717803100062c841b680072292209441391310f2e1d3c375827518ba402419d914704e203fc03594ab1c3909d6003803118160cec8a3827101fe01aca558cd483df00c47178031000e02c41b6837f01c6452441291310ea219743f38c5d092634f20c5c031000616c43358675142216e209ec0f70279044614a84510221002e0058ab48223584c2a483d30a164d4c4fb895880e316a4af783bf2346460407f86eb00e1018e8908006806307bc9ad8031000e4eb4001872f0316018c088847b229209d44128a2b16f909d60f784f30006062c0188063022214e48a48825226240244a38c070f1632ba088c1ef09e61cbc0888c431b8a46641c78d8683171cbc00393ad031609d413e94fd000e4eb40f784f30222208c412912d226240242b88ed716fd09f600d933b0f4621d48048cfc84eb062c0f784f3000e1cbc11493ad0222294413a91490b722ff41ba8e9a84eb062c0888007275a1cbc0f784f310462094896879b22624cec5fe8571171652d4187418b8e5e001c9d68003168a062c13a848909222cbc554835f10c22d0a13ac00303de1cbc5a2818b09e6086c11485bb104620948969131296a0db43a8866915a1062e00393ad000604440c58ab083df07bc0b887170e1a4eb413a80fd04ba2ea43978db30e2e04442498eab2292310c61e88250f3644c4a41923d2506511c80480ff011e1bac32e8c072c8a5f0213ac1ef0e2e4eb413a827d0e5e2faa13ec1ef0e2e4eb40b8870d02121cbc13e922f09a63de213ec72f03de4cec3d18875288e19743cd882504ea05c4386871702223a3c8ab872f045233f42dd80b32f8212244c3427583de1c5c9d6817102220e7427a801b113e09d42d691d7097a536432a88ff0b1a2e5c1538b8684eb07bc8a481ef0e2e4eb400d853929a2208c3e3801b09262d9c0a683c283df09d425e823704fa2bbc15781ee840b2ab47be8b3283df09f4386811116121cbc5ab81ef040909f69b2827584ea5acc13e800b0062392c13a80fd052e00b414c872f15b90a66804824910d24c2c588429780160444016872f16ad09d6397800b0062086c13e80a704920dc45a28275160509f60058aee84eb0e4c1a78b10846f4eb4003421b8016))))) (q (q (q (ReplayFast.packedGroup 6 0x38b48538be882672094416879b0fc64cec09940c38126000403f828f02e200140a08093000201fc14781710036166400280fd004251744f4868d06a2030c46b81b30a863a14729871b006e1dea0d9d47b0035030e41687e31506413a049c00100fe0a3c00d8599000a03f404981b3018607bc99d87990f3621dc41285e90b723a3c2a190251cb107be2cc890d10f621fc898880700020a3c2dc85bb0a86122410281ef17b5081624483af03df0db4a4840c380fe001400d853924f2030a0d9c0010d5a01fc0b8801b0b32001407e82cb027609d499d81090f363dd4412869127d9024e049800100fe06269d6828e812701fc00d800501fa024c0c4890d11021f8c0994189872a4cec853879925422622049c0010d5a01fc147801b224240bc34892a10552340203fc07f000a03f41658007012603b63b587f501c73f3c10e8fde8127001407e836d0036024c00180e3000e16644ed8aa910f621fc3cd9131100e2584bd5874f0ea216ec2dc808f01fe1bac32e84892705038e001807f0126006c00280fd059604ec00380e30ed61fd41d989e52415038e4ed887b22624e545a1407f8126038c001800726f2001407e800100fe0b2c9ef4093846e000c0039121180901267858048803703b4049800501fa08a45288001051e05c41658e8b0b1a006c00581092a521bac13691eb0485006e00280fd0452024c000801b17e103b6049800501fa0db41148a5100020a3c0c480ed03de12840d983871366429c3ee950717fe152c898870f101a453a0f7c00501fa08a400081b3070e429c2358c0281db03f4000801b01da2f420c4c0011c7a22445fc4093800208a414793ad0125050678584a10091024e049800104520a3c00280fd036626cc3f0880722923c2c7484093800a03f4114807194a200260008e8a800b00040018007000a002412e8c31156e16640388b6326761e6c41288d70b7230a429794eb183901c60028001001230c42cc8003156e0974003823718421d8c1b0818906721f84b03880711ae30a403880211856044460e928680e300040654009800a000c3868c3b000a000c386814116ca024c0388009000e07bc2508b6f0b324cec3cd87a3104a21d42dc949127e507be0a0807100120e5400280010196260c43d8f2b16dd050600280030e1a30ec00380b1046e024c0388009072a1664002800106da3174387833904b2150cb03865d01965484635409380e20014001870d225d01c6002814080130304002c007000a0974049839706da02f48cc81ef001204240c68d630a8640946a54009800a2e5c0038005012607bc2c680bd04ba166c0008237016200240888071094208140c4913504f90816259825d06da166c69c854b0a8623b42dc865d059a208a038c25d06da166c69e81f500e1002611b8005012607bc1cb80bd233209740048d4083df02f412e8a511ac1047e12e8d6b052e3502049c031000b166c001870d000e0e4c0f7811f06e6001404990af040a0a646d990251b3a150c0c691bb0b725edcbd494270202208c412829105d10a660f7811f000a166c857820506e60e4c0038109246a06340a4852f0a8653ac6f0420580061c346d886ab26750016001870d000e2c0cb488b430b1a00140108b45204a28c42a5887b0f4e521c9e2962b28961c243478143017e0a642944005800e000c5819691168616341b98457000225445a4887b087e00143c89131091224141024299a32617aa102c1af000e000c45c8b57121210fc29784910409047e0f780030e1a047c14c82a305820b1a167d4910a862f52163c09317d6001c250839300020b1c5ea854323760a34a1342c78a960f4c323940122c90b06001870d03de047c1518093000e08dc1608db31b1e04441e285431b390b0600380b1046e000c38681ef023e0a6415184a1072600041b682c1022212cc16383c50312096429787db0cba0b369c69498858f0e4c70b854b0a865ea417788ed0e12050c32e93fd235d0b0611b8093000e38bc07a899b07890a8e1518ba9057f29445f442a3846e0a8c6d88d8f0a7e0f12151c59b06da2944716896b1bed0a660f7811f0126000c3868007057e0a8c1608ba91b66044414c42c183de000c386811f057e0a8c049800706da0b045f7890d17d610fc1d7887b0a9651aa160c093000e08dc1608111058e07d41e285431cb10b1e7198313087d0b0645e8e2e857f14fc52892791b6d0a8e5f48e89046e07d4716411f80061c340038aa9160608dc058859106da2c84a4583c529da1d3c3a893950a5e128401086eb0cba2d0c5a295d912ce46bc9c6811f07ba113c3b9847f20a107be001870d000e00040f784a1057e08a41518db906e6000499d81090f46063443a852f0a86203472d42bf83de000411482bf17e2000c3868007000202c40f28db90726166c000870f04b2150c32e95211cb50afe001870d045200041608a5117f208dc0008a51057e38f20f7c59b00061c34003800103de0dcc11490af05824cec084879b0f46063441288750a8616ec72d853d1d1507be00081ef17e10b060008db8857f166c1b3896b0002294470342a380023a2c6dc853f0cc509d65f7827517d10a666db8b951b390a5e1b08a1484eb14fc93c4267846e038a0f7c23700061c3400081ef04ce06cc1148db9000e00040c487e1100e09b474b81111dd2396a088c0b10936) (q (ReplayFast.packedGroup 6 0x2ec2cc804706d616e441188250f364cec025802507220af48dd87cf0d1e091c23180b8804b000c0008abb004a009c58a404b8b3216e4412879b2ca64cec898800700060004053965b004a17bc59194b31649011e05d859900ea001c0188005008e01fc031839113d602f4013836d11da16e48dd865d104a1a3c05091310db215c2023c003017601d406085990722011c19780d3000a0e7c4f580c301a2575c018836d000e16e4412804b22621634259854b01261d3a069c031250e2da2061c031250e2f2a023c031008e2a92060c59900622ed41c58047808e4a1a05ec03117d502ee0028001001602ec99d879b104a16e42ca89c9042102ee03a8003000a00045668025004e2d6203ac075017a02ec05e83970b36000c0188005154616e48dd942706da208c775868f017e174c5528247264502f62cd800505020dac0c685b9021e040c41188250b7a098a05dc0312f6e2ee203ac59b000e000c018800101760dac331818d0b7204244128b5300ea16345188b588177000497540b9800e0014476865d0142086a053c96d15790286059916a80ff000c018800500022a6c0128027155901c6001807080eb000c0028001004251cc0168b5f104a2b343cd91311f8a2584a2391571656023c32e916b15c501c60188aa880c700c45dc404f8aca08347e3400b8062002a023c339174900c60008031051e0484023804f00c614e42a1807500e203d46d0407182223672027c04700620484027806380e20004018828f046e011c0908063030a01d4250807f071646ec347866111d901fe0188121008e01c400082b3198101d60188121008e018c2728071846e00c409080471b1d013e29f8db0808f0004018828f000a01d4069807100ea013c023836100620ce4000828f01620084250941700fe0e2c54196070fb61f74347887722624e643849287283214bc2a1865d101a46bc9c686d118de492c82891a080e3001401880750d66011c1b08339050201c42cc838b1506581c3ed87dd0fc221dc89888072732235c30c94192ad6192c2fd86ef14aa211203ac00100620a3c02383a7067201d44f494211fd501fe02780c080eb013c0238031000a01d42cc8a830fc2201c46b807f004e31fa03fc031024200041478171000a01fc1cf80d1039e27a407989d102d501fe01880750b32011c54187e1100e235c3ee9131009e322405d8e4480eb00c40238001051e01d47509121056e342203aca510061013e018804706720d84a1287db10ee166c000828f0b22013c9cc8709016209f4023803106c2166c4b588b31bf1013e018804706c2166c4b580011bfd011e11b804706da07940188a5100020a3c002804f0a5e14e42a180a101a638b407a8e1b18b201d432e875110d244b476b8dce80eb12cc25080b10b22259c241938d07ba113ca4c847f10d2414403f874e809f00140008031051e011c16a836d03ca166409085b911da208c32e912d10ee01d405880210942034c4b39521235e4e349008583009e3184605854b0c19013e01880051dae58ac53894871bae050c8c995e8808f0db40f280310b320004147804f0a8602c403a804704e2385a023c00100620a3c05880050142164421480470262256432e82c51c3a53948be4075a09e00c2027c1e500620db42cc8001051e00142dc88ed1046209432e912d22621d3c375804f016247a41898075008e33640538f051bfa3b5c0138c64814f068c66e407583ca00c449f8dd2809f19740188a5100020a3c0028e3b0cd202c466d804786fe1f9a018c005000600c40238ac3004e2d12023c0050006001c133804705aa3462023c2670452000c0fa8b48806308a4001806f046e00b40188ab9157a126455d4031804208a4001804f04cd006e0fa8b34800b011c00080bd051e001407e82cb01da00c42cc8001017a0a3c00d800501fa01d499d879b104a235c2dc85bb0a5e02e46b0407580ea029a049c6eb21f901d611b8047800202f4147801b000a03f402380310b32024c1b0833907162a0c3ee87e10f3644c4403933b11ae2e6494385bb0a5e150c2449518808f000405e828f02e2001407284a1009203940188093000202f4147800528ba0d441c58599018605c400d8047023e1a348b8871b00ea1dea023c0bd02e2006c00280fd008e0d8408240e5800202f4147801b000a03f435680c30062166481788b71a7a3c2c1c582971ac1030e05e801b000a03f42cb8539006234f419c838b250d02f600d80bc814f006c5cb4093803634f2018c01b006101fe37589ce80972094416879b0fc64cec5418a511791006e053800100fe0a3c00280fd0036024c0618133094205042c6804b00420e542cc80e526760dac2dc87990f4614bc2a1887710ea1d643848161096641fc39488d3113247ec0754161a9223952072c0a7000a03f400d807f0126030c0998001051e0504010859917d6090c83f85b902c203242a180e517a9029e000807f051e001407e801b0126030c09982cb028216340108171104a1e6c898933b17d60db43a7824309661bac05341418b32050446b8171059604ec0c58be8828320943cd933b057d04ce03f80c300020622061c093000201fc147801b0b32001407e80c309420504099836115061f743cd913126760b3c3874133828204cc000828f004216642dc85431c5e2f1c8128e168283166409988d7072a) (ReplayFast.packedGroup 6 0x4460008e80821f00046bd41078002344a082c00d00324532081cecd115e407a080c24f2d5a1f9a07ec40d1df103d6300927281cb0394076c3a125d903964cb93da81870d4495a40bb86b2094448d40b58b165292048c023000d013e0008ccf0e2a342a011c2b90046020401180470002008c5f6800100463a34000804f0046001401280912a3e00b40f08d64812300041b38091057a078493393b70e1248fc654409180020acc667404f800a008c027808180023a4a027c1f928710016002804f004602d402281130dea4e5443787c10b8600b2027c001004636d2002c001012215940118005009e3a8c6e48ea91c1e0b441568143230e35e2027c001055a013c1888193056632a2027c0010186356a002c001004602440698565000a325c7518e7f1d5253ac05d8a590ff1001600080230122001474083110566344a002c00100465c0c04880d3008e020424c8c53009e0012040c0011cf20cdc18892c120ca09a46854005800212640408df106220012027c001009e3a32069c00117d902460118565016a024422b80c3055a0052061c39f01a227240df878f141e03842bf857904aa4a2a048c0011906000426081710e8e58f404880011d2a37ec2f88e8c812b02fc04a40b580022fb4011c2b9016a008c3f9858727aa37f47448a491b6d008e15980228183355498d8c74810316742bb8a87225a21dcb15944b290e4f1438884ff0faa02043264023816a008c74880c10186034c98d8c8081a70ac46b140c386ca4e9c24f8e6b063637e2060d3d51d1d02f606f96768177407c80584fb09f25664b1540238572008a05cd57d2669008e2b593c300464c6c9ea82ad1acd008e9ea8e97016a008c05c93d5190a2e8c9ea8cd1049e0cdc706402381724f540118c7b1aba5a440278e76804702e49ea8c850b3a0e2c1b2968d290e0cdc0119065258223643ed845f0bfd013ea4586ab0b6e4a0c47b94830fb61bac16982d90cde013a05cd3d51886565c6c340b78b123f6205ac2b927aa2fba053c05d2539029637a81f281230e241b291df11b20f043ed4021822612b49ca886910e61f543be8021263901fe2ac81272a6212cc88f93e52c2602441a980a500fe06549e684690e62015cad840a180025b5c6da4095a56e52f2049c1272a624f942a693f705260246b6481a50f12029405a407f8b1e049c25993e50a9a47ec54789ed034e057c05b40759dea1dc403a8b91082a430203ac4212ec101c6000935480df000472b4063822e05640d2404b8d8a17f2002c001199e00146894047800236d2022c0011d0d00c60008cfe805b00046fd40258002320a005c0010015008637a845d08be109c45a401b8cd2199c66b401580023592005c1ed199d00260008e94800f00047184005865a17c2001c35103a50006000800300dd0006002800113ba002461d801b0042001c00a90250b1a0014005854b146221ec3d38118802b006c0058599002a42bc0048db0804300940108074800300140228027003600042cc802d215e0dcc0128005000e011408d84a1004200246c98cbb1b760e2c18585770d1e21dc231939906b6095c384966d006218ec368833d127100c64ae85f70c821b42016c005008a00940108003001201c2000c005008a0094010800900020982012c009000a018c0058027005a00946e289eb1b0d00960028063004a41e4013800908f6006c00583730012018c0028025004e00b4003804b13d623b432e8669014232ba016c003005a2c12012c00b0b32006c1b98063000e00240028015114e00946cb8dbf06161634347855b197e00c46e28a311b0e1f741714025802a002c2cc801b06e6011c0124075801236ca038c0271609018e0048c3b002a002c022801b00120014b348db7003616648578373000e002400282810eda1e4407f8107020248f42de808f104621a42dc85bb201214bc2a184891972597c65940478d6a1aec18540458012005461d801b001217846c7401580120052018d14903ee2092012c0091b1d006e01880091751002e0008db9001300c400280250a5e000c003800b0012128400d858d29d6018c0238543267604243d1952910ea1baca23865d00e212cc27684e921fa011409b80190dae1b4c8d0869b148214a2038c0211ca9011e003852f29d6163400280470966373443d87a70232000c00280271585011e010804680c7001c00580250a5e006ca758001143a08a200dc00b2d22009403185431ca6018c005933b0f4621d4a23865d130200260058007004a14bc0028001003614e42a1933b02121e6ca9488250dd600242c694eb1caa12cc27684e9008a058c10885bb0f2601c43b68e5880e3000472d40098036002c0129691267601c400490b90f4621d4a23865d0212001c0028e2d004e0284722876d1d1101c629c82828037002cb4880070006009429780630b1a53ac00d84b31b9a20940aa820b0b32498c2dd401b800e000c002800104d601c400d853716ae12448568f8f0d6a2b7432e80a10351006e0018071000a2cd4599804b026a006c04a8b1d2cd22b52038c0012101018e00596910121002e01280710a8614fc29c852f0062018c0058bd506da001c018800509360f4c406886910ea1f8c54180bd2bfe01d45e386ff0df20e64013893323362dba03ac3eb2f59018e0188be8809714e4016404780062d12012c00500ea))) (q (ReplayFast.packedGroup 6 0xa41c49167015a014c972807b007600d424284ab07722452056d1871392147c06886b300520e2497289d7015a1ec4255847701c102b69298027073e15bc27084df2e4a283a014c6b30052033405686ad037e461c0ad819925ca0864ac840ad833a1acc010833f077e02b20cec0290d6600841de81bf00e6065c0ce81a1061e0e6c93f83ab03a6110446943bd804203343599347015a1ab40688f3101d202442e484aa815b03343598021205e0c441cf80d1230e503c07480e1147a02b42554165a1ce1afc87140f3a68e0242066c0290b5a0e8caa9816509e62064a80402980421acc014934709e60c3a014c6b3071200840798f3102ba501c4cf83110d5a033406484bb22121ee40148f1d146e106486840f3a68e1acc1c4802101e6024405185c902530bac34484ab077243e2079c02107120d0c1de83c1035a20bc0d580f30252056c97a8a3d11a62264216886510f247221e0c6b3077f06fc18743bd8d6600841a1838909560ee4877838900421acc1dc84ab077a43d420b91db2e8e42fa1dec38900421acc1dc84ab25ca50ec87d90f906221e3c17543b9891a0b3207ec0fd060d0e26010806e83b327242bc9302818336942d3858b1e9a048c4698f88817341047ee4021855e2cb498d8d61016e472c35984bd0d124c6c1c48021060e5acca4e81c303b21d5405c86ad222222dc5cb80c11946285c04c823981b63cf20ecc0b7097a472cb59931b03b2253c11c83b929de2e6c65393b91a410ee65d08cad2772349211ccd5f29de35620ecd31b239602dc25e838900420c1c9f58d691012347a05cc3bf095a14d411c931b1a5902de59683bf004202e41dc80b710220c1a05bc3bd016e076498d8f571a5a0ccc53b8b96877b02e483d83b9a636358a0ecc0b9016e008498d922f02864e74a778af31a9e15040ec8d3117360ccc47a40b9816e008498d84ad01722bbc29a939d0b4e0e8cad3931b15de070c6a580fd01820f2c4b88b970b164da461f8ca30996347a07ec49f106902e6256802126362bbc6b48535047234b205bd31b1a79008607e931b1ad202dc1de931b1a5a4c6c1dc80211a7a02e46b1855311ca4b345cb8a491a3d02e698d83b9004234f405c88a110f50086a4d96b31ac62e5c2ce8021129e347a1dfd31b1ac103f607e931b273a352a1dec1c3018103f607e81c32396030207ec0fd07734c6c2d393171ac103f622b83fb0d6648bc0ab929901921ee450f846d263613041e586670ad6475ca6c85dd0c9e0f8485a80fd218502de2b580b6870319a4018427f8ad61d2a0fdc68905d640b20efc535077107668e5827e810f2e1408480870062076460c81df03f6161c9bd8d15072e16849888d0d029648d20fdcb850062021c0ec8d072ca61e743e0838119a1077e29785510aba0efc68641d9970a07649b5852f0aa2157460a81df182507669d08b85059605c409d8cfb0212480c0ec81fa87030af419788c883f705c466285411ede15440b492e91999021e01880870a5e4dac5968d070a82290c67641d98dea07ea043c171170a407c1c0808703b20ef466c43bf83be341a1ded49d0bf2159c2a885a71e5e496c064904b24464fe20ecc55d02120ce47b3897b0e7a3ddc37a90b91a11058e2548ce0810f0e0480f8163170a0424165808713ba0ecc16a87f5031625ec39f820926ce07621c0d01f059605c409d855d0061021e0b582cb170a0e0485c8087020d0eee06c852a839316841cb95ad03910ee619c810d1f150edeac192cf23610ed63338cf0875f176ca26438d871232ac3388d5c871319a43338ca082ff224c757817f1eb9075e8cb81d6870b0cbc15e86f5266d0dd616289d50e4d0dbe4a7804686d30af4084969486c700b408f832f008d0d861d0824f224202bc1bf810129f50d7e0118346869f181430586d6865b0dec1ae8a6f135e02ac19143278242082414c432595ca43dc35d86c3221502f606f84bb00e601b49e6924306a602f413d432386a6567a190c195120d0c7e059867f0942120218dc43900760f9a18bc23f044a08f47f98fd324623afa000c00127a50c4e0008bf4862300048c8430f80021f0a185c00124590c260009052860f000435443018002585a17fc0012a1d0bde000963c85df0004b8142ed80025ada175c0012a190ba6000967e85cf0004b6342e5800255b2171c0011d9d0b7e00094f285bb000470442d980022b2216bc00115bd0b560008ca885a7000461642cf80022bd2166c0011cd90b1e0008e98858b000469942c180022efa15fc0011b090a8e0008df0853300046ec429780023842149c0011ce90a460008c8a851f00045a742838002380a13ec0011c7109d60008d6c84db000474f426b8002342a134c0011d19099e0008c9084c700045fd4261800239e212ec0011c7d09660008b748487000463c42378002314a114c0011881086e0008c6284230004593420b8002389a102c001136907e60008cbc83ef00046d541f580022c1a0f9c0011b7907be0008dc283cb00046ca41e18002372a0d9c00116a906a60008b16834700045ae419380022d6a0c6c001155d062e0008cce8313000460b4185800233da0b5c00119bd058e0008d1082c300045e64159800230020aac00117c505060008bae826b00046ad413380022e72098c0011ae504860008d42823f00045a3411b8002391a08cc0011931) (q (ReplayFast.packedGroup 6 0xf541c585a51e5a42345ea83671bc20ab45758d4d1492053468d8d4f0aa241ba1edc38b07b635421eac06f095239621c5c06f07163e4c1f6825b07a90fb61c5806f07f62f540378f930b4a0ae4676808d1b465a4498b8e5e8717396c19ec2b9067a01bc9c78e58867b3964037936b00de157472c842709520fb41c5833d060e127455f433d8b3a01bc254833d06ce581c7f5868f0e7e1b521c5c38b00de31bc5998e5d207e0cf421243ed87da2cbc213c06f27aa3962199c7dd0662477a066c33307160d9c85380cc884b29dc5ea43fba6d2339a1fcc0ff2642278a1f6c5a106ce25ac6f0417f9bc205a4b0f414d829a0ccc86b417382e60c1a0bac89302ea05fa1f5c5810b8d0fa619e818d86760792089c29f031a07d4089828e87bf222491043dd829200b21edc2b11cb10f5672c82b719cd0f4e09081330046477c50f82d2872b0824016432d81d603a404f944884e724acb3a820304e64934192c325010109ce139966f217903365008a772c0e033483286db0c961c4c42a4177aca6457445a4145894a0e52046cbad028a0e843ab913f11ce460c351868307a6040c23283d302061d5c1d0913f11ce093c14e814506f62eb4046832d00be11e48c186a507aa31d40bb8e2087ab1d5c1d0913f11ce093c14e814506f62eb4046832d00be11e48c18101011e0f5433384c487ab37f4642923d0f3244b49f394b51d1d05de081824f053a0dec70a832902ee0c1c2b583b687a72eb40408a470572001a1e7c36706e205aa005c00b057d0956531878f037e03444d080e901c20d6c1aa8255094258d21e6c0c305390eee045835c875f542c034433f83125acc5c24321810e07e2189c13b02d23d7414fc313008d091e95b896a838b0e3c3e78247038908d603c83f5126d07f642480e083af24fc14c418180da0c820bdc3cd07a60f3c1ea8efe82074d1c072c10307320ec41aa83b326364e74072817b0302127c254830703ae487c0b987370aba45049a083e083af0f941f1860f00a906061cc83b106aa0ecc9ce85cb0e6e1cfc2ae914101d6010492083e70dae4d020bdc03b046903961d9939d02060e641d8835308c24d6c3e2931b01ca12a49b5938f03fa1cdc39f873d0aba05a452c86d50dae1a7c0bd8307053e0c4442e95831faa075c0c08413080e3eb20ebc85902960534626417b9e5e46fc4ae40e587320ec41aa935b01ca162424f8f2f245649741d781d729f503961d9810307320ec41aa931b060e03949a0872f25da05a439b8173077649c2072d35b07321a2418383b3273a040c1d8835508c21f1498d81ff01ca154439f855d02d2296414f89d724e2036438083d90c6e0cfc0c0817b102e37ba1eccf211a010a7e0b489e325263d72072c0e526b60e6423081ff060e4e7408183b106aa4c6c2e5870102e605a42d193270af6270414f92e5045d040e1cc83b106aa11843e2931b02764c440b4855d0b96127c183870102050eee2e580dd02e50e562b483d900f20eec07441fd83fa482401c80ea870f062490b810683270b5c15a8192866f1c9c19b812086eb193ca1786b0825336dc084812885c30ccc19c82be85bf079413e89d505310a5614a8121072a046a14ac38b070e043a138c2cf06ea09d20fdc2df214d00ae1b686f5021a0b82000c00100561acc187400180021e3c01841b1866e07d2000c2b704b60004015827102c1000635984f3073e03440e789c903f6160400085c913d228e40588295036247da138c66904b600ac0688a8722ae13141058873011e1df4138827d290a0844894802884e313cc3598271000100ae1ed802b20f200c21edd6b301a600b41ed82ab00290f6e01384f304d25b6c00443d980f2129407543d78d224f1c90b93390bae21ea19fc637067d0f561e984071e1d0f4e1e683cf083a101478043cf8842107c86d43cd9dfa434c211840d21a90f168118ec923f240121e0c42f10d90efe3338e20877b15ec95d4311862229cc4a288e087731684b7a41819f6a3ecc1fe8fae82f7205c0a48c7682ef0cf419a8dd082e705ec0bb817303023e1a0bbcec502ee3aba1d5c5a30693148c2bd9326827f468496a8019001a06ac0d28343027d0cfe24685d0862329cc188841507fa3c02188cef7081242ca095c78d0256351a128c8d3208908662c48f2f271a16049c4408d84a2027c046845322890676036807301be037453387b8825336dc0868bf6819b0e2c5f040c585be04cc056d0a70e4d026e0fc810705ae09ac49f818a800300ac4ee800080570abc00a400180020c440cc40018d6602b4014838905020e7c068833f22be45840948001049e0a744fc9193005612ac1dc90f90136199c0aa409b8d6612ac1dc90f9033a199c105402b84b600a41c481c30d66115c05997c1131e46cc0668f5921ca3cec78c804d00fa00ac062809a833b1acc2558307077243e433381f721720442000c0ad02520cfc01480d30d66457c8b380d1230e009c90286b3254a08640ce866920563dfc15b800102120792094c0d1073e0e2401381d9039e04a44f480b114690cfe2ad81d2833b07e40b590b905ad02b6056868f0622156c0ce81d282531acc0944219820e0adc08d41d3800e0adc018419d873e1182056c0ad03331accab240ad815a40ba062c0c50f01033635f90e90d7e103c78d40ad873e0d248c389c90a3e16042bc86b322be) (ReplayFast.packedGroup 6 0x8a024d475009102de05b800081eb1b1407a41b18a361b8a06ac605063500860108000802706fc00940a1882201ba009d3e7002501de17081b080570b7c108401383ae004c01580770e5e0c3a03bc55901aa1c8c50c93df04a6249c152825f0e820d441ac82352c6e19f436395c100e900ae06a801303661cbc0f88693005607c4040801300ee088409a402b81024f8443a87e300560b9c1e9402b85620202009c0a129de08dc0d982d901aa08a419c836703ae16a4152802b03f6275412c8291015e163c2a584b300264944061402ba9de035411482bd03e24f7c1488243021a00ac1c28de900dd028600a81d703660354110808103e24f7c18382e12e6a1f7489880a084430ac40d941d783fa1cbc09082a702d503562d4872f0eee06fc06a81d714324f640f8906f124e0a9439f85550d320d441ac85f7044209560fe800684434cfc4f9908483fb0acc15682d483b346748e9818a83af0a940df872f07420c3a06ac1bf01aa1cbc9f3830e838f0ae40404159a2ae00c206ac0d5124e0a940ec953c81ab06fc0ac855520de1cbc06a830e803f1fa400f813882b31c8c49382a506ae0d440e381590f06249c39193e7037e1cbc3a181d9061d071eba2950282b3071c2ac82a506a20d5c493806f037e1ddc397872303ae1d0c43c82e502b1076650c93d683af1884ba285f70d3219220e3c2a506a20d5c493872320de1d2431097450c9106fe2a885d90e464c9c1d5939d22862a420d9c72f000d06b62a0806e83531c7c52e41a38aba17042df92d8833f093c1bb839906b9061e32c858482ff4694ba3955d09b21c141f291fb105d05ee47382a082db06b40b6830681f703dc07d816082e758c40b94161834a05ca0adc011003201ea06bc94d11ce039a065c0cb029622da00fc01f0032035a03ac075089601ba0acd09b2122104c851415785ca3e02099c06f200e3fea005c809268e002cb7082b505ad002e02393470e5e0e743e280010266461417f816902ae46c400c800d026e5b8400094b902b2167c0ad800b03da50b45c2415b9ebe042415a8b8482af4d1c397800102660bfc1ce87c52dc2055c0acc2b50311055e19d859f01a64ceca16907d0f320d3489696a5038e1f4400541338e5e0e743e28001055e0b4c16281330b3e50b20a6c4a9016227a490180eb006e0862068c06f13ae469481a406b80d601ba04dc3e90362084202cc44902f601ba029c34f07cd009e4ee931b00020204013809b029a0952013d31b0002020404d84af004e03448c394e12096014c1cf80d1263600040409187004e026c4d2814d03aa15e451c837d294a4cbc61f835d28b24874030805901d2050636484a7019b275c0374053a76a5164029409b819a461c0a1802701a24a6498d809b02b103360139187263603440df815702b607f4048409ba636001c98d8171073e03440ea8595230e050c0139299019a0764159809a819b0504066815983ea08440d181a905a206ca066c15905d2429c10281e1019a0afa0acc1e504ba075c08d4141828205840ac82c105a2098a0a6d31b029a0e7c06881d50af2009c8c3800101020d1c0bf8a39294a4cbc61f945900c2016407486c9094e01bc456856f0b9d014e8c38053037e009c98d8001010201ec253839f01a205344d288bb0002020425780d1073e075407485792c46014c61f817f80020204068839f2bf20d540a6904b134a538425781d5276a15fca2c92bf094e039c90889810aea497c37d83030dd10536000808101a20e7ca0281bf230e03840ab815b109202441a1825482931114188806e814b173c0374087879601be0a68e17265a36741a5806f033e4cec5ea406f869601bc0438799225a4d1c0cf8149014a0bec0a48341129e13d49a3929102fd05260438187044236844a7814884430c741108de0863b01bc0439347033e0bee61b8b2d07f204ec7bc42218e5e253c1ed8798830f021c3cc912d03860524397838b1bc105269a38da106824a4c0bf40878f3244b40a480871caa0296a5a8de0810f01bc0a49347033e2f54043830716662afc2c485a7165a171c0528b30810f01bc0a480870f3a20140c38b2d06f20e242588e5e830f05243cc87c718de061c72d87fb1bc1061e037879d100a052463784b1266231b20a4cde100de168c043819f17aa0dac3d188750f3a1f043cb93470aa20fb41838109065e0da417d81eb0dd60524110839b0bf2527499381432196061c90d80672b660d24732822e844331c4a588c6882931e743e0819f17aa0dac1b4832f02120af43cb87990f8e05241c7831d0442061a1edd12d07b50fb6408806e86974d1c5974087810e378403786b30f3244b41f6834b0aba4d421f6cde1057a4d1c0cf8bd515fe59421a5c06f1c9a12745038c6d296a3972043c19f17aa378415e934708ae0c1c1979651268e115c183806f0f321f1c04391411f261cbc384888506962cb4635434b9a9a0d2c72e4087a68e115c18386b30f3244b40cf8bd507da3984abc8c6d097a5b9c04343eda68e115c183806f0f3244b459683db98d60e2eabc8e5a86f30e24731419f87b64eb41ed838b00de496c9b4932106f24c942e583b3033e4cb42ae873f13a2084c3a6438b871601ba1edc14d1c2d0f5635f902687174da43598689205a199c3348ce4829b0ae40a6433d8cee1a64369414d867a396c03783db27aa)))) (q (q (ReplayFast.packedGroup 6 0x4c034811f000e0114077818904ce043411440ef808e077c13440c9802601a4064811f05fe0c4a064c01301e5028ea8f80a301830054054c2ad000d028e051811f2a3e01a4009816905fe0e7498a84610e565be4069813b053e085498682271ec1028e05193470026547c07780910686060407880b90152001a05bc33d016b16cc85040a98336021c7fd40a3802602bc98189431f7a15e407580e1094e1b7c05c81410eca1d7c061871d0e4227ca034d2990192518c91781b123ae1a642d6800300d20492024c27d05324f2c12e402b874e061a001c02b0006127c058945d009217244f480eb06a21a3401b8a968007028c01585a70b16030441b81bd0152027451e8002814702d4015c02b014502d605b837d060e169c97b80b5023a04bc1e58a2d26d2234c12895a7029a561c02f835701d21294148816b05ea22a4b9c416bab2210dca7c8739043d028e01380a2816f02dc0578027014602bc90480272d66162c0c7834702d502de01380b70056028e0fe80a2816f4da441b858b0b4e3e2406492f706a22a5c01b80eb09521a240dd8f21106e162c2d38f8901924bdc1a88a97006e03ac25493692d66340415780b6831f036406f91fd208a063c0de40a3ad66001a015c1c1004e028cb8496b300560ab4138439f8c421924972802f003906767fa902103f6400a01cc3f50bb621b402b80391036080c03d90690aa6088c0ce43258da20c920e9c1d301010d361fc834d073e094c85a43f9a18643fc0fd90dc87db3fd40f89002863f0c7c85f43eb8d6e442487581f121a10fa635b902e87b70d44999421182fe3b147fd82111ffd05fe0bf806f04b23fb21e9c5a30a2a411c8e2401d803a03b4926414d8b164c0c67e82b51d1e12a49d09203029a22ac0d043cd9eda3dc40d98eac8797162c61f41e78bb619140f342b7856e2b62160c0a5109e0ef2121c2c103ae090c77d42c19e0e0b0485b43bd877a0f2c129825f1e210f2e78181bf21b90ef678a90ff04b243821ddcecd1ff6084480542c387763c4477c82c31e290eee1dd90c3037e43221ddc2d100de43fa1dac66907690ebe9958e6e874f0eec2c243a387463c0c78881f11df10e8e1d190c304b242d21d1c06f0422437208bc117106d0e7e1a690c885c323f44c282e08037006c67086690ce239ba1cdcec504a63b0219ccec706723b121cbcffb203e01bc766438b9ff640540eb900a87134b7c47e80ea86f302bc9878a8c86d70844777436980260242077d1cf01dd029e1e38a23014e140a1aec7350e7619044fe89ee869b0b0c0f890e0869700041a4c3dd00490d162f692f12a810c7e786821121b1078e5a580fd81fa047a077c31f03c603bc25083af2c8501a61d1800101021b8407784a10bbe01a20c6c351249101de03b818c86730b0c75f433190ae0d448c1431d8946093c1e6417f9d8207c475f4085810a05fa165c03500720c8a0bfc47108a905160a2817e849b21b436f80e8834340547fd82b103ae068481341cb841201ac758410d86e207b419d810d0dea1dfc258410b82160a341448fa282173cfc1458f4081cf15742b39386817f039c9b48aa9017e2c0c18383970b4202cc24f810b27de072a085c7a7225a4d843ed89f4817f2c8499680be81cf1d540858b1106da0b2c2d0825b1b5202fc59088e32a760cac4f887db288e581c93d86ef0de644b477885d30c96186412681ca817f0c1c059849f0206039c9ef80bf169228cc99c431b86e61d4c4348873225a1df4a428c7f25720a0a188c1ad00d61e52173c05909be05220d0d7af2015066e1568274832b001c198802c8303082c156813482d73bb4968920c81af0d64b3b80c280ab0d1402a40d595224d3a02ac0bd0336035c0b5873b00aa03520b5c1a1017a172c03c80d7007602f40d0819b00da05ac06f88fd07ca469413985db0b0612dc3dc8181231e477206bc31105ce035c0ca81a1033610c439d84ef06861cd428080231c6e2f2c3968d9286230b9c03c81a110da0c0e17482fba002405c0f88ff285cf06840ca80bd00f20b9c99342e985d2094c1618fec85d33ffc0fd8ff085cf15ec5489307212d0b8601d83e304e7161cb4e42238afa0faa0c0c8e71da505ae05e81a12785035e05e819b0b1606f41a988370342037c04e83bd030102f61a280bd034201b40ca82df1286001c1a180230446004c039892f129a035cad887350e4a0b842ee916f06a24774a2d816b0d9e377c38086b082d74d0418740d785be01b44a681a1032a250c00383430046088c039807923f24c1c1fa93fd0bb6067410180d70f0a3f5413c816b014209cc42793df061d09ce839821d209102f60d0806d032a0b7c4a180070686008c111807300f2066c05e827323f22bec2ed82e184064772139c19b05be250c0038343004606549e6835b06ae0d4c05e81a100da088c00980732b621cd48ee967504065e3413d934104e50b7e00382b3856600c216cc027004901be20c806e85a3106c03742c3882e01ba160c41500dd0ac6209806e854b107c03742918a7601ba131c53300dd097e207806e84b310340374253881601ba121c40900dd08d6203806e844310140374211880601ba0fdc40100dd07c61ff806e83af0ff403741bf884601ba0d9c42100dd05ae20e806e82c7058c0b5407f80fe0b0a082c37f020902e696f80b88183045c0604023874e) (q (ReplayFast.packedGroup 6 0x501ca0285ab02ba4f241a883590ab206a4612861d01b2035a0a3c02704aa4d1c000802700060ecc194814d028e05561538726828f000c0a380d2829b0c8416b4147804e0a9c0f682c52d860b3a07cc575096a03e20a0d35f2cde1b5a09bc8b50505010e4098137008600f4191413b84765ba48fb411d895a14d44b840ef8ac61ee2053c243063d026602080ea80ff07143cc406985b20052022c6b3067e06240d7894f064100de07784a90132001c01b84a9023900de2548099006e0f3c0348027008a1284253802500fe061410581110546091c0a3830702aa4f94a3780df03ee024c82e826080ff12a401684a90d6600dc25080450132009c012806900fe034c00480a7028e001a053c027004a0f3c0b18247014e0c1c7eb854d03f2238c3f887da80ff12a435980370942011404c8027004a0f3c03484a7265e04ec0b1810703f2091c82e830700fe09aa09dc037094212a40228099004e0f3c03484a70012028c6c4830700fe09a204cc4a9029a0b642548037006205342548141027619c40ab839d262a034c01280990b5a475c0ea86c70471055e01296b301a600241c8801512be0dba0a6c13b095205040228037071e053499790ab00620dc48e68869008e0af492b8014829b04ec254803701a62a1c0184141895200b209dc4a909420b32022c4a909420b3424484a7006e12a409d8141008a42ac0694045808a00c4043809908dd05062548037005a04ec0188371239a21a400a824926164cb4023413b8952001c01b84a9056503be25480370061028e0048007005a2374012406985fa12a40138069014502a606e82008147004c0a040698952095c1258068806f00dc05480a301dd00de01b9231015212a405e8feb047e409a054c0ef006e129c05480dd01be263cb4f83308153128418384a7006e464c05480cd021b469407840a9895202a4086837b01360d44250830701de129c01b91930d961b248c180db04f246940bf806b025f3af439f8ec4821b02a4254810d09420c1c06980ef049e129c01b9193040e09dc06686350d961f9cb399125011e07ac172923d0f3e01ac3da8244821b03bc12784a7006e464c250837f23ca52844aa82770d96263c0664105847e4002077c4a7094203bc01b40f180d656d2077d19325a2084c10a94dd001a176c1f280cc815300dc25084a723264d6c968821329ba49a4006884f019900de01b932d006e0ddc05480df0177035c1d8407b858a1c9c08784bd0ffa0b4a01bc4a9006e034c05480dd025e1acc03d80bb017a01cc17b80ef02420b141b48727029a0af45248fc304ea4b2c10640ef9fa20a247a140bb815201ec254809b01ba04bc1a38fd11e860a2400a407b8152037425380ef0176056c03d958506b207540e785ab2b0d01ee05d84a901de02a406f930f01ba04bc25084a707ca488403d81cf00ae030c36386cb0276402a05dc4a901de02a406f930f06f6037409784a1094e01cca0380bb07ca21b413d86c70d963f5c07840ef815212a407780bd000e520401640ef895200dc06980a901be037409784a1060e03bc00a930f0bd61b1c34c869d0186542c2fb40ef800e00941b292b712d600b201bc0a901be037409784a90942129c1bf810d0006250cb849303006e10cc183807b00d215ec2bc8057020a546c6a4817d01de15bc0ab417da60615e42bd87770a5a0e94392837882af01a429280151ea61b2491482f8815312a40ab8395094202a418384a700d63aea0abc12f09520052054c4a9094e128409780a9030e4d1c0ab80910ab205f20c3d347015e0dfca3b81b92e121c9c19b80ff04ea367c16240a989524d1c054418189a201a2097c12f01ba037c18e412f8c3a1b2c36491630542036c06140a389524d1c051800681a3093c513829c814712a42508027094e0604184812f014603448c9861c825f0d0c2218157232604ba0c0c4a912aa034c1278ecd047a06047fc83511c2906067668241204d028e12786cb01463fe20bececd072e08cc8d28fce82d70bb4177821a82af0d0c3d9414d8ab20014003414185fe05a47c640f182763fb48028f47051a03c209dc14103f63fdc09d8f448283408c7a5813b851a0052097d09506d64242092c10f11a20b12086c0df037103c609a808704e9029e1b3953b2b2e5b14135867104c1028e1a8967280d3028c05380f1224e01a42979075000e07f417e86a104ae2672034c0a701e2449c003810d203e01a400980a3009212842538125014e03c4ba381fd0d420e8493e93d9247e15fc39997210f720332092c3f125125ebc115410da03e029c07880690092129c25097470146065c28b810d03fa48fc39980cc823b0aa400a410d814e03c4893800680d30124253801300d215bc17f81691f7503c602484a70942029c00980690686515417f83070ade0324077806b1d6903be0d68291058d032647e886d1f0a3e1c0f88f828093032405182550632029c02493d101e603c2024c0a7101201a4009816905fe055c05380a300260ca41a18341023e0f3c07780d3009207f4079c2fd0ca618b2077c0a706820df407780f1074248cc31640f181460952077c0a701460d041ad82fd04a9032640480a781924c540038045002603bc05180a703fa0c5401880f305ba07bc19580f081e712b413182cd008e021c26540f185ba07bc13082bd02f903be05180c9262a) (ReplayFast.packedGroup 6 0xad4083818905aa0b5c1cc834b00590116b7c82de8087001c16f93ad0d120bac4ec92f3210e0874830403386e60cbc15e807f267500b60038081225658ac3d3913102b1001e01b8069008a001c016803301d602ac05983070086191c10b928d00d63aec75f8ec3044a02840974043800e187401b800701d600cc03491790536052402c8325286a4902019c007006e03a2016c04300d200b40248181006501260218069002600b2019c045008600dc04b8090800f013c0228043006e02540248013067a377c43380510df259b41a9835706b60b2c3b08141009600cc3a1835f000d01466ef80b6809f01140218037012a012419e8ddf10ce1bf405a4045808601a412a4043806e013c0248045073a11843959315268e00dc19e93df06ee377c52688670bee4704435895b096a0d6c0218579009613c44758276808b013c98a80d306e60e74230800100d24d1c00982ff0eaa078cb7c8051046e0b4c114804500e2042412487ba80a3167c0288727054e07e2028d07d285a0e4c162404fa65a013c1e39347006e1b4c02880a300d6027432e80690002023c6a490a1145e034c1b9807b017608dc1148109070a044c1079680817707a40f082bf0b420cd410488b12de6044c15d966c811f01a400a82a7006e013c00082e3268e1b4c051808f013a041c0fc836d03160af41e187c90f9a1edc3d582850399028e03480a2813b00dc02786d3268e01a404e80a3859e0c1c33f80bc813b00dc027805102861b4c32e83c700020f7411b932d04520db404793df1a92428451780d3097204241c281130a961be45489300811f000403482d3054e0112028c08f009e01449a3811f0146052c04780a3013a0a5a051c001046d027602783c7268e047c035805105225be40e4408f809e0f1c9a3811f00a20a4401b86d500d200041808169011e043c38a83b30e6a1cfc7dc408f806e013c36a806925a200049a3816906020f1c08f805105220cd41048f9b0e7e3e82028d347023e00dc36a83c700d2000409882ff02d24b4416e81cb0216082419a843100a23e7c7cd8f9d0a3a4c24996873b0e7e088416d81ee809f4d1c03480010d1e023c08f82ff07660ca41a0804f1a92034c03d82e30146027413381ef0ffa0b7204ec0010b3a027411b907d057d0276104809c8147000408c81e10e8e41f204ed56f2da5013e0349373006e035c1d98341018a01a49b98001268e023c0b482ff0d8a4bf47d2804f013a08747ca404f8d1e0ecc1a09347011e047c05187c5070601a4000816905fe4dcc7d2830b0652011416a818b009e07e43a3875c813b01a433882a70269023e079932d013a01a41ba809d0d8a01a49b9808f105659d4ac8408fa68e0c1c6a480d306e6027451786c50652023c3a0854b0aaa0c44089408f9a92034c1b9809d06ee19f432e86c5006e1bac3a988730efa06d404780f92dba138c05d82e681f301a4913409da68e00dc36b86410c7603cc183932d013a028c1bb85fd06b60d6432b914b075a11fca1485f6813b00dc36b863b13024d1c034800107665e3439f8afb0a52487c09d92bf013a515c07440f3a65a03169d6934700d24f7c05182cf017b0a9c16b40a381a601a40518045020e062c3fe81f88147034c0aa8001054e07b409282d280d302f4034803701460c6404a40bd806e028c18c8095017a028c01b86d70da60ecc992835306b902f60b8803701460c64000809505fe291c85580471302034c19d806b2ccd028e01b865d01e602549a38a472156034c1b9811f008e028c08497ab0dd63b6a051c03701e602549a380bd023e00040b482ff2156034c523804706760bccb33852f0146296415282591f61028e05180bd006e03cc04a8647078e03e40f389b70e821a2c4f786e5033d028e01b80f3012a4d1c5238363014502f601b80f3012a42ac0698a47268e197406280ff0e761b544db869f017903fe0628329006e03cc04a8399014603fc46286d506b60d54320863b0e6a59b450940ff818a0ca4051854b006e03cc04a90ab01a64d1c32786c50e8211fc520834f060e13bc03a80ff00ce04549864113812a4d1c000828318fe0a3c13687fd03e5028e01b80f3012a291c9a390ab0226034c32e94830f321e8c8968875028e028c09b803701e6025452393472156044c06994830f3244b432e87a310ea051c05183730732000415e8385038a31fa0a3c1f5116a0a3a062c03701e60ecc04a40bd80021bac526831b051e05dc0fa40a38002078415f9579045102560ca8121023600dc0038367014603147f580bd07521f6c074912d012904860008024805b000401282550236028c0908037012e4f7c06982f70059025e057894301d500b60038009256e0d9c062927b23be00b4a9d88d90e261f6c3ee82ad02a2053c778879b012e04d2090c007014651dc1a180d3005a4d84199411b838e001a051c007023e0d9c00080a2822b00041a440d78dae1874b9491dc818b00040b54069a68e047a000c001129e01a2056d37f013300ec04c4069800e070c1568068800721b47f14001828e035c25e80270002020401b8115052a0bdc9ef83070006034c1b980ad02420a640f2811b2d4e0af414396012ca20974062827d0a9655ca056c2ad0159031606b8147097a0d1c17b800101024f7c1838003004e3f4419382ad0189035e0a380030002020401393470122))) (q (ReplayFast.packedGroup 6 0x1f4001808f007200cc8c9803724ea008c8cf809500c6024c7c88849017a028404882c30036048c0bd82ad0719008e03e8003006e467c7c880230136057400180610002010401b80432326467c2ed8f91040607fc01f80e1018603443f44043a3264772011c0230006467c31780d48047057c02197050002000c021804500b20b0c01b8127025a026c0119347077e38ca02cc76f00ab026c89d40458006000407480eb00ea01740418985071100ce0198041871201d2003c2c902de0f8c07d80f2800b0ef47cb86bf0d6e438c12c8f1680070004004800302da4d642ed83b70459000e00280030002002405c80a501360b04008800d02de28da001c0010012001405c80b700e215fc8d28059006e197413c83db01b61f94020809f0c1e457c079800323060644032926d0e8100169a3800100b200dc34483bd00360ae41d740018002017a001c98501e5000601c85810af2000c06f80dd000203ba001c003000e015401c83b3006e019c0368079011e0fcc03885791c66001407683028007019c01b800700aa00e41d9807300f2037404780710206011432486270c4638cc15080030bd640cca678d750e2a34d2003c0550152001c022c603005e1d12003c0790072019c03980a9251a00dc081943b00aa0ecc06f80dd0c92189c03882a1057204ac2bf80451c4251840798667000e5f1c8524045857204ac0228e21010e199c86640a980aa00e41d980df00e6037401b806700da01ac038858101f23e448cb80fd01525f2c415881b2cea516c1379207149d02a601b80671f2202a207ec0550c1203f207cc05500720ecc06f807300f2037401b806700da023c1f980710b0215e42bf810511fa0f9407680f927ca457c0118ed31f2e04ac811825302c904161a686bf05f5000608b800082070e7c00040ff87a6000200ec01d000103f613f800081f30b8400040e781ce000206ac0d5000103ce139800081db051400040e583460002071ce4f0001035e111800081a70eac00040c782060002062d3310001030610c8000817f03b400040bd9156000205dd25d000102de98c8000816b42a400040b392760002057d1cb000102ae9d38000814b4aac00040a3a74a0002050d2fb00010276993800081374c440004097a62e000204ad3690001024641b8000811f168c000408d8b7e0002040c547000101fe2af800080fb154c000407b8aa2000203bc587000101c62d2800080d7169c0004069894a0002033c49f0001017e2e5800080b7171c00040578b820002028c58b0001013e2c48000808f15ac00040459c760ad41578cdb1a7e030c8c1403980024a9c02a807900e600e40238fe3008a3f92023c00100724a9c02a8079008e3ffc0278843201a0e240eb8ff0809f000425480dd01be013c947909e809f00047938f4900fa3ffc0268303062e0e7c80d828d018e1e1c41f83d128764062023c00100724a9c03c8067008e12a406f804f1e4a014418182e91fda0e7c1e2943b07da119c35b8e6e80a34a3c082404f80f2094c0f88317251e46941188fc8808f00044218389008e3ff40f88fee808f08840508fec807347e400080790b9600048c9803923b9000e7f28003008b094c0f88fe1251a3f9a016c02d1691010e0d38055034900b607e8001005a009c5a5804315862c8405f82b680870004072802c8067485400040318aba0002016ca85033100968108f2908ce3fca00ac5670001002e2c284d70279002622380a4800f3b8c970874a8003001c018804300a20ddc0048399000202bc9d6804f047500060698001004a014400483990016010c018802d2cd20784019829680130054022812100a24eb4069800b008600c412d80070102015c02893ad01a600b4005800701024cec3cc8877278e0022022c00b006200b40038081024201140699709008e0db402d83b9052e2754136405b805a0a8c4ea8292808f010c02340458242002c021803104b6001c040804500af08141eb81e0808b0484016800b000e0204084933b15261e643338877008901460058094809f0d14341404b8c560126024919e801700c4b708001005a05c4009816905fe010c018800b000e020403b80c1049e0e841a38fa90d863e9c380817880874cb40038043061d012602b8182808b4f1c0884043948e0112018c03101a6010c0038081288e21a489682b5005a00040ec818880630b7c85580308087001c1c0808080630054003803105560202016c11f000e4d1c08d400b8016189c8d8804300be00b4003808103260d2c7c640438016189c8d8800d29ee4b440218377148e17348f19673016603d2021c02d0092026c0218fea8093002c9688045800e0122021c00700860114024c095011a074a022d2d10015010e1a3802da68e0b7c04a800b2462189c0038001005a0ca494292d122ee46c41b0808d001a59bc00981dd0e7e008c10d829904ba054c26e82331d6d00b604a800b2462189c016824f12aa0e8404694f7236257e4006966f00260bdc000802304360a6412e8153144a3aca016c00b2462189c0038001231e017c02d832d0356038421d80b30955002e00589d901c64cb4495400b93b2038c495800b000e0254046830e80170b7c003808100024d1c01686b7056a0b5c005834b070d00b616f9347008a07740218001005a004c4ad82ff02d250f47df402d800e020415780d30002) (q (ReplayFast.packedGroup 6 0xe2405883c9000a3a3c5f78e89023a38ca003c077009e4b7a001c05f0003000c03b800b00d2001c00081db260e008c0478081096648948fd92208003001c001800100ce00dc0348009251e00eca1883e500820012004c003000201a4006800900ce00dc034943b002d0036006800300ce00dc8168f91018a465a006c00107aa00f432e8003000201a4004c0310025001e001800b00d20384003800900620842004c0030016019c034802503b61794044801a800f006400080070c0a182c00240078006001c01880d6800b003c0048004800f01a403383e5001a4d640018001003600740b080110052001a008c06700d24d6400183e5001a0074008801b02c201dc05a8166803b01dc02a401980160384033803700d2040c14d8019234a477200cc037006601a408180cc800700dc03480030206006401b806700d250ec001401980020fa4816401387d643a486781f1220d003e004910c8007409c034806700060f84000803700263e4400c80250d72003a00cc067006e49ca009d02d0d7e0002002c6b92221000e002902700021ae400080370006457c00280090bb601a48888475004a003e86881fb21d5002635f86b7221d0016033800b24b200141da8000800b176c01b80690c021814002800322be000403380090766031c0109347004a1cfc01680d3074640bc1ef80cb0191002630080690016496430386050002019c83090cf1e7a099415c974b19ad001601b800322be17742ef800100ce01a4004800f08ea0f8c00280110026018a007c02f002e00262ed8024800700dc001801d001601c43b2835906a245bc0078069005e475c00080670d120024023830d0e6e00b400b88fd0ede05d200bc0690265003e2ed806700d2486c1fa92f901fe467a004c105000b46d447e80048007002402b8033000500260348037249a00240678067002e470c00e8019074201c42ef800b001e000c07095c506b60d5401580138a1e12fa007c519251100260349275006e49341d080270bba177c0338003003a1cdc023830d001203740078455011657c2007c5df00d249d40018037003a1cdc9268027008e0c34004807b00ae01c42c2815b097d002601b8047005a01ec005806701c205d47b280e48007000c01b924d00d202fc0178302800700dc926802700e2019c03491b511fa1dbc1f1800f001a470c93a80090b0a007402b8003061a0582004c06900ce0f8c00885df002612fa000c0090002019c01b8069007e00ec47e83e5008303148af403f80820004019806900ce00dc0048003021a00b201ec037007d0026000803700d2040c000803d00d200dc00580671cde00cc0044041806e000401fc069020500f603380370d1201a4033803700023e4491c9197017e0e84005810101ea49cc305803d019a48ec06e818c807b464c0684033801601a40254001807a00fc0348037006600040128003005a019c8d2803b01e100fe01b806700d200f48d2800b109e09e41ec400380ce01a4001805d00fa0f841f185df0bba004425f8062807b0004019806902660096005806900910006034803700ce000402d8f91006639bc012800b00d201ec0ed40258016009403480cd033a037401e81fb1e8a3c8c7fb828d009a213430d403d9e4a119c7f64009804a402c0fd8ffa8003000431880692326019c2ed80330006002401e83e126b20f94059803b008100f60348302801301a400091930066019c31885db00120f84181400980d2464c0338003016600f4004935900860f9201ec07700d6019c03480dd03a25164ac3801107ca0bc2000c03d000203742f5400180ce179400580e1011200cc01e82810002176c034803f00120f849ac83e50036010e8258160807f019c2f2800b01c2022401b8033007a0a04000802d0bb639bc03481db00360f840218e888037023c03b91a88003019c2ed800b00d2000c00081db07de038400d91390fd20f9401f403d80ce00cc034805101ba00f48d2822e80a300dc1508d6680730a84028403380c2189c01980dd054200dc028403380c218940338069007200ca031c08d00ae003c982405b8bb600c41f0403380c2019c31285db00d208441f0935900ee05b402d857f0065018603480370c92002c92c860700d200dc033943b00160f62028c5eb1acd00e601891b50775002e03480df0072002c047808d00a25ebc10840518016023401c80df007b01a401f400b8072037c03380690016014403b8057042200f401fc339007e0b440df8ff0807b468496a813f02e5002e034800b010a179406b803d00f60fc201ec00b010a17942ee80df007200dc03486490199002e04e80630b0a00e406f803700d25ebc108800b00624744288400b80c601a401c80df2f5e084402380690072037c03197af0422161406d8037005a025c39f873902ea018401e80f70272002c0db86e710920c148d9806480c7161401c80df00d2016c066850d07e20fcc2f38019012e12fa030c03100f6039428881748073019c03487e525be177403b80850072015604684d50b0900e6034806700aa037c01c80df00d2019c96b80551d8e405c12c900080ab015496f405d80ce01a403f800280b300c402f4045a042404411a9002808706b404390710516431201fc03f067101064448160807f405c0378ff280730e6c0df825f1ffd00ce39d80e28047023c03e80388037) (ReplayFast.packedGroup 3 0x402f8001000a1cfc00a807b0062000c80a9027056206cc7fd83f71d990016002801500f6000c31980072b2100160028002800f000c03d83c08007000400180150715000e0008015006202640298002800b01ec00a97ae8007001c001800100b200141c440038002000c03d824d00b2001c04c80ad01ce0f540224007800601ec00081a0800b000402780bb000601ec12680590132039c1f380c1000a00d406c915f0006011c9378038800b00040028605014d0016000805901d2457c0028149071202bc0588007018e0024016801f265a04a41e64009800202aa003c001000e02ac01640078002052400380a300b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41568 : (runProg 6 (evenMask 217) (s41568,get4 s41568 0) p41568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h64 h72 h80 h84 h88 h91 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have u24 := (R (R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88) u128 128)
  have good : Claims4 f s41568 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R (R Z7455 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z932 u84 84),(R (R Z4524 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,Z5186,Z1821,Z1821⟩,⟨(R u113 Z2549 113),(R Z5687 u91 91),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3886,Z7614,(R u1 Z207 1)⟩,⟨Z1148,Z4670,Z1148,Z1148⟩,⟨Z1973,(R (R Z5286 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2779,Z5810,Z2779,Z2779⟩⟩,⟨⟨Z460,Z4187,Z7819,Z460⟩,⟨Z1353,Z4982,Z1353,Z1353⟩,⟨Z2209,(R (R Z5484 u39 39) u103 103),Z2209,Z2209⟩,⟨(R u124 Z2987 124),Z6850,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z580,(R Z4376 u91 91),Z580,Z580⟩,⟨(R Z1552 u126 126),Z5091,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2319 109),(R Z5589 u91 91),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,(R (R Z7296 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7474 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u20 Z992 20),Z4567,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1837,Z5224,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R Z5717 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4077,(R (R Z7717 u64 64) u128 128),(R u72 Z277 72)⟩,⟨(R Z1197 u88 88),Z4908,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u72 Z2072 72),Z5422,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2822,Z5849,Z2822,Z2822⟩⟩,⟨⟨Z495,Z4219,Z495,Z495⟩,⟨Z1383,(R (R Z5004 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2235,Z5515,Z2235,Z2235⟩,⟨(R u124 Z3030 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z611,Z4434,Z611,Z611⟩,⟨(R u93 Z1594 93),Z5114,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2398 45),Z5611,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3456,Z7325,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3814,Z7516,(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4599,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1865,Z5242,Z1865,Z1865⟩,⟨(R u124 Z2665 124),Z5739,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z314,Z4104,Z7748,Z314⟩,⟨Z1278,Z4928,Z1278,Z1278⟩,⟨Z2136,Z5442,Z2136,Z2136⟩,⟨(R u24 Z2856 24),(R (R Z6784 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z511,Z4251,Z511,Z511⟩,⟨(R u124 Z1452 124),Z5028,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2257,Z5536,Z2257,Z2257⟩,⟨(R (R u124 Z3099 124) u128 128),Z7064,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z722 u77 77),Z4466,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5137 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2472,Z5637,Z2472,Z2472⟩,⟨Z3566,(R (R Z7398 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3857,(R (R Z7560 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1102,(R (R Z4631 u39 39) u103 103),Z1102,Z1102⟩,⟨Z1936,Z5262,Z1936,Z1936⟩,⟨(R u62 Z2742 62),Z5773,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4144 u91 91),Z7782,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1330,Z4962,Z1330,Z1330⟩,⟨Z2177,Z5460,Z2177,Z2177⟩,⟨(R u113 Z2928 113),Z6812,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z551,(R (R Z4339 u39 39) u103 103),Z551,Z551⟩,⟨(R u29 Z1501 29),Z5058,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2282 124),(R (R Z5559 u39 39) u103 103),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7175,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4492 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1759,Z5159,Z1759,Z1759⟩,⟨(R u113 Z2509 113),(R (R (R Z5664 u39 39) u91 91) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3618,(R (R Z7434 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,(R (R Z7459 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u20 Z941 20),Z4531,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1825,(R Z5210 u91 91),Z1825,Z1825⟩,⟨(R u113 Z2553 113),(R Z5693 u91 91),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4052,(R (R Z7629 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u24 Z1154 24),Z4678,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2030,Z5292,Z2030,Z2030⟩,⟨(R Z2784 u126 126),(R (R Z5819 u39 39) u103 103),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z471,Z4197,(R (R Z7829 u64 64) u128 128),Z471⟩,⟨Z1357,Z4987,Z1357,Z1357⟩,⟨Z2213,Z5493,Z2213,Z2213⟩,⟨Z2999,Z6856,Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),Z4406,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1556 29),Z5096,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),(R Z5597 u91 91),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,(R (R Z7302 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7480 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z996 20) 24),Z4576,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1847,Z5228,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z5721,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4086,(R (R Z7726 u64 64) u128 128),(R u72 Z284 72)⟩,⟨(R u24 Z1203 24),(R (R Z4913 u39 39) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u72 Z2076 72),Z5426,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2835,Z5865,Z2835,Z2835⟩⟩,⟨⟨Z499,Z4225,Z499,Z499⟩,⟨Z1413,Z5008,Z1413,Z1413⟩,⟨Z2239,(R Z5522 u91 91),Z2239,Z2239⟩,⟨Z3042,(R (R Z6940 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z615,(R (R Z4440 u39 39) u103 103),Z615,Z615⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5119 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2420 109),Z5619,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3463,Z7347,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z7525,Z87⟩,⟨(R u29 Z1044 29),Z4606,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1869,(R Z5248 u91 91),Z1869,Z1869⟩,⟨(R Z2677 u84 84),Z5749,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u72 Z328 72),Z4118,Z7754,(R u72 Z328 72)⟩,⟨(R Z1304 u91 91),Z4932,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2156,(R (R (R Z5446 u39 39) u91 91) u103 103),Z2156,Z2156⟩,⟨Z2872,(R (R Z6789 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z518,Z4318,Z518,Z518⟩,⟨(R u29 Z1468 29),(R (R Z5032 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2270,Z5542,Z2270,Z2270⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7075 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4472 u91 91),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1712,Z5141,Z1712,Z1712⟩,⟨(R (R Z2485 u80 80) u128 128),Z5643,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3574,(R (R Z7405 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3873,Z7578,(R u20 Z149 20)⟩,⟨(R u24 Z1111 24),(R (R Z4636 u39 39) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1945 u46 46),Z5268,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2749 62),(R (R Z5789 u39 39) u103 103),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z4158 u39 39) u103 103),(R (R Z7790 u64 64) u128 128),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1341,Z4968,Z1341,Z1341⟩,⟨Z2183,Z5466,Z2183,Z2183⟩,⟨(R Z2942 u125 125),Z6832,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z561 u91 91),Z4343,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1505 29),Z5062,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2286,(R (R Z5565 u39 39) u103 103),Z2286,Z2286⟩,⟨Z3317,(R (R Z7192 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4500 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,(R (R Z5165 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2513 113),(R Z5671 u91 91),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3635,(R (R Z7442 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R (R Z7463 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z981,Z4551,Z981,Z981⟩,⟨Z1829,(R (R Z5214 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u113 Z2557 113),(R Z5701 u91 91),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z255,Z4063,(R (R Z7696 u64 64) u128 128),Z255⟩,⟨Z1164,Z4691,Z1164,Z1164⟩,⟨Z2047,Z5298,Z2047,Z2047⟩,⟨Z2796,(R (R Z5827 u39 39) u103 103),Z2796,Z2796⟩⟩,⟨⟨Z477,(R Z4206 u91 91),(R (R Z7845 u64 64) u128 128),Z477⟩,⟨Z1364,(R (R (R Z4994 u39 39) u91 91) u103 103),Z1364,Z1364⟩,⟨Z2219,Z5499,Z2219,Z2219⟩,⟨Z3016,Z6864,Z3016,Z3016⟩⟩,⟨⟨Z594,(R Z4424 u91 91),Z594,Z594⟩,⟨(R u29 Z1566 29),Z5104,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z5601,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3427,Z7311,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R Z4589 u39 39) u103 103),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1854,Z5234,Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R (R Z5727 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4091 u39 39) u103 103),Z7734,(R u72 Z288 72)⟩,⟨(R u24 Z1210 24),Z4917,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2107,Z5432,Z2107,Z2107⟩,⟨(R Z2839 u103 103),Z6766,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z503,Z4229,Z503,Z503⟩,⟨(R u20 Z1418 20),Z5014,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2243,(R Z5526 u91 91),Z2243,Z2243⟩,⟨(R u124 Z3082 124),Z6964,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4447,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5123,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2435,(R (R Z5625 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3495,Z7362,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,Z7536,(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z4619,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R Z5252 u91 91),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),Z5757,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4122,(R (R Z7765 u64 64) u128 128),(R u72 Z334 72)⟩,⟨Z1316,(R Z4954 u91 91),Z1316,Z1316⟩,⟨(R Z2161 u46 46),(R Z5450 u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2889 u88 88),Z6795,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z529,(R Z4324 u91 91),Z529,Z529⟩,⟨(R u93 Z1484 93),Z5038,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2274 124),Z5547,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7094 u64 64) u128 128),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4479 u91 91),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1737,Z5147,Z1737,Z1737⟩,⟨(R u49 Z2497 49),(R Z5654 u91 91),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3591,(R (R Z7412 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z176,Z3877,Z7590,Z176⟩,⟨Z1139,Z4650,Z1139,Z1139⟩,⟨Z1954,Z5273,Z1954,Z1954⟩,⟨(R u62 Z2754 62),(R (R Z5795 u39 39) u103 103),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4164,Z7803,(R u1 Z420 1)⟩,⟨Z1345,Z4972,Z1345,Z1345⟩,⟨Z2187,(R (R Z5473 u39 39) u103 103),Z2187,Z2187⟩,⟨(R u62 Z2963 62),Z6839,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z565,Z4352,Z565,Z565⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5066,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2302 45),Z5571,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3321,(R (R Z7196 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z903,Z4515,Z903,Z903⟩,⟨(R Z1812 u103 103),(R (R Z5171 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2517 113),(R Z5675 u91 91),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3665,(R (R Z7446 u16 16) u80 80),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R (R Z7469 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z4559 u39 39) u103 103),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1833,Z5218,Z1833,Z1833⟩,⟨(R u49 Z2586 49),Z5710,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,Z4072,Z7709,Z267⟩,⟨Z1191,Z4719,Z1191,Z1191⟩,⟨Z2068,Z5306,Z2068,Z2068⟩,⟨Z2815,Z5838,Z2815,Z2815⟩⟩,⟨⟨Z488,Z4213,Z488,Z488⟩,⟨Z1376,(R Z4998 u91 91),Z1376,Z1376⟩,⟨Z2229,Z5510,Z2229,Z2229⟩,⟨(R Z3020 u60 60),(R (R Z6873 u64 64) u128 128),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z601,Z4428,Z601,Z601⟩,⟨(R u93 Z1581 93),Z5108,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),Z5607,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3451,(R (R Z7319 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,Z7495,(R u65 Z64 65)⟩,⟨(R u20 Z1004 20),Z4594,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1860,Z5238,Z1860,Z1860⟩,⟨(R Z2649 u60 60),Z5733,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z292,Z4097,Z7741,Z292⟩,⟨(R u24 (R u20 Z1219 20) 24),Z4924,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u109 Z2121 109),Z5436,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2847 24),(R (R Z6779 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z507,Z4234,Z507,Z507⟩,⟨Z1425,(R (R Z5021 u39 39) u103 103),Z1425,Z1425⟩,⟨Z2249,Z5532,Z2249,Z2249⟩,⟨(R u124 Z3092 124),Z7017,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4452,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5130 u39 39) u91 91) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z5631 u39 39) u103 103),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3531,Z7381,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3850,Z7547,(R u65 Z125 65)⟩,⟨Z1091,(R (R Z4623 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1925,Z5258,Z1925,Z1925⟩,⟨(R u113 Z2726 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4132,(R (R Z7775 u64 64) u128 128),(R u72 Z380 72)⟩,⟨Z1323,(R (R Z4958 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2170,(R (R Z5456 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2893,(R (R Z6805 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z542,Z4328,Z542,Z542⟩,⟨(R u93 Z1490 93),Z5046,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2278 124),Z5553,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7162 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z830,(R Z4486 u91 91),Z830,Z830⟩,⟨Z1752,Z5151,Z1752,Z1752⟩,⟨(R u49 Z2505 49),(R Z5658 u91 91),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3613,(R (R Z7418 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3881,Z7605,(R u72 Z185 72)⟩,⟨(R Z1144 u88 88),Z4656,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,Z5280,Z1967,Z1967⟩,⟨Z2770,Z5802,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z4172,(R (R Z7811 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1349,Z4978,Z1349,Z1349⟩,⟨Z2197,Z5480,Z2197,Z2197⟩,⟨(R u124 Z2975 124),Z6843,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z573,Z4367,Z573,Z573⟩,⟨(R u93 Z1529 93),Z5072,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2313 109),Z5577,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z928,Z4520,Z928,Z928⟩,⟨(R Z1817 u103 103),Z5177,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2522,(R (R (R Z5681 u39 39) u91 91) u103 103),Z2522,Z2522⟩,⟨Z3677,(R (R Z7450 u16 16) u80 80),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R (R Z7456 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z933 u84 84),Z4525,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1822,Z5189,Z1822,Z1822⟩,⟨(R u113 Z2550 113),(R Z5688 u91 91),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3927 u91 91),Z7616,(R u65 Z221 65)⟩,⟨(R u24 Z1149 24),Z4671,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1974,(R (R Z5287 u39 39) u103 103),Z1974,Z1974⟩,⟨(R Z2781 u126 126),Z5813,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z465,Z4188,(R (R Z7822 u64 64) u128 128),Z465⟩,⟨Z1354,(R (R Z4983 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2210,(R (R Z5487 u39 39) u103 103),Z2210,Z2210⟩,⟨(R u124 Z2988 124),Z6851,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z581,Z4378,Z581,Z581⟩,⟨Z1553,Z5092,Z1553,Z1553⟩,⟨(R u109 Z2322 109),(R (R (R Z5590 u39 39) u91 91) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R (R Z7297 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7475 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u20 Z993 20),Z4568,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1838,Z5225,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z5718,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,Z4079,(R (R Z7722 u64 64) u128 128),Z281⟩,⟨(R Z1198 u88 88),(R Z4909 u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2073,(R (R Z5423 u39 39) u103 103),Z2073,Z2073⟩,⟨Z2828,Z5853,Z2828,Z2828⟩⟩,⟨⟨Z496,(R (R Z4222 u39 39) u103 103),Z496,Z496⟩,⟨Z1384,Z5005,Z1384,Z1384⟩,⟨Z2236,Z5516,Z2236,Z2236⟩,⟨(R u124 Z3031 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4436,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1595 93),(R Z5115 u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2409 109),Z5613,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,Z7328,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R (R Z7521 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u20 Z1009 20),Z4600,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1866,Z5243,Z1866,Z1866⟩,⟨Z2666,Z5742,Z2666,Z2666⟩⟩,⟨⟨Z317,Z4106,Z7749,Z317⟩,⟨(R u93 Z1286 93),(R (R Z4929 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,(R Z5443 u91 91),Z2150,Z2150⟩,⟨(R u24 Z2859 24),(R (R Z6785 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z512,Z4252,Z512,Z512⟩,⟨(R u124 Z1455 124),(R (R Z5029 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2260,Z5537,Z2260,Z2260⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7071 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z724,Z4467,Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5138,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u128 128),Z5638,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3569,(R (R Z7400 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R (R Z7563 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1105,(R (R Z4632 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1937,Z5263,Z1937,Z1937⟩,⟨(R u62 Z2743 62),Z5775,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4152,Z7783,(R (R u72 Z401 72) u80 80)⟩,⟨Z1333,Z4965,Z1333,Z1333⟩,⟨Z2179,Z5463,Z2179,Z2179⟩,⟨(R u113 Z2933 113),Z6815,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,(R (R Z4340 u39 39) u103 103),Z556,Z556⟩,⟨(R u29 Z1502 29),Z5059,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2283,(R (R Z5560 u39 39) u103 103),Z2283,Z2283⟩,⟨(R (R Z3260 u125 125) u128 128),Z7181,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4494 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1760,Z5160,Z1760,Z1760⟩,⟨(R u113 Z2510 113),(R Z5665 u91 91),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3619,(R (R Z7435 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R u1 Z18 1)⟩,⟨(R u20 Z943 20),Z4537,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1826,Z5211,Z1826,Z1826⟩,⟨(R u113 Z2554 113),(R Z5694 u91 91),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4055,(R (R Z7631 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u24 Z1155 24),Z4679,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2041,Z5293,Z2041,Z2041⟩,⟨(R Z2785 u126 126),(R (R Z5822 u39 39) u103 103),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z472,Z4200,Z7833,Z472⟩,⟨Z1358,(R Z4991 u91 91),Z1358,Z1358⟩,⟨Z2215,Z5494,Z2215,Z2215⟩,⟨Z3011,Z6857,Z3011,Z3011⟩⟩,⟨⟨(R Z590 u16 16),Z4418,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1557 29),Z5098,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z5598,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3390,(R (R Z7305 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R (R Z7481 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z997 20),Z4586,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1848,Z5229,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z5724,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4087,(R (R Z7731 u64 64) u128 128),(R u72 Z285 72)⟩,⟨(R u24 Z1205 24),Z4914,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2077 u103 103),Z5427,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2836 u103 103),(R (R Z6730 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z500,Z4226,Z500,Z500⟩,⟨Z1414,Z5011,Z1414,Z1414⟩,⟨Z2240,(R Z5523 u91 91),Z2240,Z2240⟩,⟨(R Z3051 u91 91),(R (R Z6941 u16 16) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z616 u80 80),Z4443,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5120,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),Z5620,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3465,(R (R Z7352 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R (R Z7530 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),Z4607,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1870,(R Z5249 u91 91),Z1870,Z1870⟩,⟨(R u49 Z2682 49),(R (R Z5753 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z329 72),Z4119,(R (R Z7758 u64 64) u128 128),(R u72 Z329 72)⟩,⟨Z1307,Z4933,Z1307,Z1307⟩,⟨(R Z2157 u46 46),(R Z5447 u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2878,(R (R Z6790 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z519,Z4319,Z519,Z519⟩,⟨(R u29 Z1469 29),(R (R Z5035 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2271 124),(R (R Z5543 u39 39) u103 103),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7076 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4475 u91 91),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1723,Z5142,Z1723,Z1723⟩,⟨(R (R Z2486 u80 80) u128 128),Z5646,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3575,(R (R Z7406 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3874,Z7581,(R u20 Z161 20)⟩,⟨Z1114,(R (R Z4646 u39 39) u103 103),Z1114,Z1114⟩,⟨(R Z1946 u46 46),(R (R Z5269 u39 39) u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2750,(R (R Z5790 u39 39) u103 103),Z2750,Z2750⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z4159 u39 39) u103 103),(R (R Z7793 u64 64) u128 128),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1342,Z4969,Z1342,Z1342⟩,⟨Z2184,Z5467,Z2184,Z2184⟩,⟨Z2946,Z6833,Z2946,Z2946⟩⟩,⟨⟨(R Z562 u91 91),Z4346,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1506 29),Z5063,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 Z2287 124),Z5566,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3318,(R (R Z7193 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z883,(R Z4510 u91 91),Z883,Z883⟩,⟨Z1799,(R (R Z5166 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2514 113),(R (R (R Z5672 u39 39) u91 91) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3637,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R (R Z7464 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z983 u84 84) u91 91),Z4552,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1830,Z5215,Z1830,Z1830⟩,⟨(R u113 Z2558 113),(R Z5704 u91 91),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z256,Z4064,Z7702,Z256⟩,⟨Z1167,Z4694,Z1167,Z1167⟩,⟨(R (R Z2053 u8 8) u39 39),Z5299,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2802,(R (R Z5828 u39 39) u103 103),Z2802,Z2802⟩⟩,⟨⟨Z478,(R Z4207 u91 91),(R (R Z7847 u64 64) u128 128),Z478⟩,⟨Z1368,(R Z4995 u91 91),Z1368,Z1368⟩,⟨Z2220,Z5502,Z2220,Z2220⟩,⟨Z3017,(R (R Z6868 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨Z595,Z4425,Z595,Z595⟩,⟨(R u29 Z1567 29),Z5105,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2381 u126 126),Z5602,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3430,Z7313,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4590 u39 39) u103 103),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1856,(R Z5235 u91 91),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R (R Z5728 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4092 u39 39) u103 103),Z7735,(R u72 Z289 72)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4920,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u109 Z2110 109),Z5433,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z6768,Z2840,Z2840⟩⟩,⟨⟨Z504,Z4230,Z504,Z504⟩,⟨Z1419,Z5015,Z1419,Z1419⟩,⟨Z2244,(R Z5527 u91 91),Z2244,Z2244⟩,⟨(R u124 Z3086 124),Z6989,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4448,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5126,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2440,(R (R Z5626 u39 39) u103 103),Z2440,Z2440⟩,⟨Z3498,Z7364,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3845,Z7537,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4620,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),(R Z5253 u91 91),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),(R (R Z5761 u39 39) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z4123,Z7769,Z340⟩,⟨Z1317,Z4955,Z1317,Z1317⟩,⟨(R Z2162 u46 46),(R Z5453 u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6799,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z531,Z4325,Z531,Z531⟩,⟨(R u93 Z1485 93),Z5041,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,Z5550,Z2275,Z2275⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7100,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z4481 u39 39) u91 91) u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1749,Z5148,Z1749,Z1749⟩,⟨(R u49 Z2500 49),(R (R (R Z5655 u39 39) u91 91) u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3593,(R (R Z7413 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3878,Z7591,(R u72 Z178 72)⟩,⟨Z1140,Z4651,Z1140,Z1140⟩,⟨Z1956,Z5276,Z1956,Z1956⟩,⟨Z2757,Z5796,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z4167,Z7804,(R u65 Z434 65)⟩,⟨Z1346,Z4973,Z1346,Z1346⟩,⟨Z2188,Z5474,Z2188,Z2188⟩,⟨(R u62 Z2964 62),Z6840,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z567,Z4354,Z567,Z567⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5067,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2303 45),Z5572,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3323,(R (R Z7197 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z908,Z4516,Z908,Z908⟩,⟨(R Z1813 u103 103),Z5172,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),(R Z5676 u91 91),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3668,(R (R Z7447 u16 16) u80 80),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R (R Z7470 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z988 u91 91),(R (R Z4560 u39 39) u103 103),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1834,Z5221,Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z5711,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4074 u91 91),(R (R Z7711 u64 64) u128 128),(R Z270 u8 8)⟩,⟨Z1193,Z4904,Z1193,Z1193⟩,⟨(R u72 Z2069 72),Z5309,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2817,Z5839,Z2817,Z2817⟩⟩,⟨⟨Z489,Z4215,Z489,Z489⟩,⟨Z1380,(R Z5001 u91 91),Z1380,Z1380⟩,⟨Z2231,Z5511,Z2231,Z2231⟩,⟨(R Z3023 u60 60),(R (R Z6877 u64 64) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z605,Z4430,Z605,Z605⟩,⟨(R u93 Z1582 93),Z5109,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),Z5608,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3452,Z7321,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,Z7498,(R u65 Z65 65)⟩,⟨(R u20 Z1005 20),Z4595,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1861,(R (R Z5239 u39 39) u103 103),Z1861,Z1861⟩,⟨(R u124 Z2659 124),Z5734,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z293,Z4099,Z7742,Z293⟩,⟨Z1254,(R Z4925 u91 91),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5437,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2850 24),(R (R Z6780 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z508,Z4238,Z508,Z508⟩,⟨(R u20 Z1427 20),Z5022,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2251,Z5533,Z2251,Z2251⟩,⟨(R u124 Z3093 124),(R (R Z7026 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4454,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5131 u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5632,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3555,(R (R Z7382 u64 64) u128 128),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3852,Z7550,(R u65 Z126 65)⟩,⟨Z1095,(R (R Z4624 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1927,Z5259,Z1927,Z1927⟩,⟨(R Z2731 u125 125),(R (R Z5767 u39 39) u103 103),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u72 Z383 72),Z4138,Z7776,(R u72 Z383 72)⟩,⟨Z1327,Z4959,Z1327,Z1327⟩,⟨Z2171,Z5457,Z2171,Z2171⟩,⟨(R u49 Z2895 49),Z6807,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,Z4332,Z543,Z543⟩,⟨(R u93 Z1493 93),Z5047,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2279,Z5554,Z2279,Z2279⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7169 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4487 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,Z5153,Z1753,Z1753⟩,⟨(R u113 Z2506 113),(R Z5659 u91 91),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,(R (R Z7419 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3882,(R (R Z7611 u64 64) u128 128),(R Z191 u84 84)⟩,⟨(R Z1145 u88 88),Z4658,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,Z5281,Z1969,Z1969⟩,⟨Z2772,Z5803,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z447 65),Z4174,(R (R Z7814 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1350,(R Z4979 u91 91),Z1350,Z1350⟩,⟨Z2198,(R (R Z5481 u39 39) u103 103),Z2198,Z2198⟩,⟨(R u124 Z2976 124),(R (R Z6847 u64 64) u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z574,Z4370,Z574,Z574⟩,⟨(R u93 Z1531 93),Z5088,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z5580,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,Z7202,Z3333,Z3333⟩⟩,⟨⟨Z929,(R (R Z4521 u39 39) u103 103),Z929,Z929⟩,⟨Z1818,Z5178,Z1818,Z1818⟩,⟨(R u49 Z2527 49),(R (R (R Z5682 u39 39) u91 91) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3690,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R (R Z7457 u16 16) u80 80),(R u1 Z14 1)⟩,⟨Z934,Z4527,Z934,Z934⟩,⟨Z1823,Z5208,Z1823,Z1823⟩,⟨(R u113 Z2551 113),(R Z5689 u91 91),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4050,(R (R Z7617 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u24 Z1151 24),Z4672,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1975,(R (R Z5288 u39 39) u103 103),Z1975,Z1975⟩,⟨(R Z2782 u126 126),(R (R Z5817 u39 39) u103 103),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z466,Z4194,Z7823,Z466⟩,⟨Z1355,Z4985,Z1355,Z1355⟩,⟨Z2211,Z5488,Z2211,Z2211⟩,⟨Z2992,Z6853,Z2992,Z2992⟩⟩,⟨⟨Z585,(R (R Z4392 u39 39) u103 103),Z585,Z585⟩,⟨(R u29 Z1554 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z5593 u91 91),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3382,(R (R Z7298 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R (R Z7476 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u24 (R u20 Z994 20) 24),Z4572,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1840,Z5226,Z1840,Z1840⟩,⟨(R u113 Z2604 113),Z5719,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z282,Z4083,Z7723,Z282⟩,⟨(R Z1199 u88 88),Z4910,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u72 Z2074 72),Z5424,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2831,Z5856,Z2831,Z2831⟩⟩,⟨⟨Z497,(R (R Z4223 u39 39) u103 103),Z497,Z497⟩,⟨Z1385,Z5006,Z1385,Z1385⟩,⟨Z2237,Z5520,Z2237,Z2237⟩,⟨(R u124 Z3033 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4438 u39 39) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1604 u91 91),Z5116,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u109 Z2411 109),Z5616,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3460,(R (R Z7331 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,Z7522,(R u65 Z70 65)⟩,⟨(R u20 Z1013 20),Z4602,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1867,Z5246,Z1867,Z1867⟩,⟨(R u124 Z2668 124),Z5743,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4107,Z7750,(R Z321 u8 8)⟩,⟨(R u93 Z1287 93),Z4930,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,(R Z5444 u91 91),Z2151,Z2151⟩,⟨Z2867,(R (R Z6786 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z513,Z4314,Z513,Z513⟩,⟨(R u124 Z1458 124),(R (R Z5030 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2263 u60 60),Z5538,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7072 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4468,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5139,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2483 u80 80),Z5639,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3570,(R (R Z7403 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z139,Z3866,(R (R Z7565 u64 64) u128 128),Z139⟩,⟨(R u24 Z1107 24),(R (R Z4634 u39 39) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1940,Z5264,Z1940,Z1940⟩,⟨(R u62 Z2745 62),Z5779,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4155,(R (R Z7786 u64 64) u128 128),(R (R u72 Z402 72) u88 88)⟩,⟨Z1335,Z4966,Z1335,Z1335⟩,⟨Z2180,Z5464,Z2180,Z2180⟩,⟨(R u113 Z2934 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z559 u91 91),Z4341,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1503 29),Z5060,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 Z2284 124),(R (R Z5561 u39 39) u103 103),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7188 u16 16) u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4496 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z5161,Z1761,Z1761⟩,⟨(R u113 Z2511 113),(R Z5666 u91 91),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,(R (R Z7437 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R (R Z7461 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z954,Z4538,Z954,Z954⟩,⟨Z1827,Z5212,Z1827,Z1827⟩,⟨(R u113 Z2555 113),(R Z5697 u91 91),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4056,Z7690,(R Z244 u77 77)⟩,⟨(R u24 Z1158 24),Z4680,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2042,Z5294,Z2042,Z2042⟩,⟨(R Z2786 u126 126),(R (R Z5823 u39 39) u103 103),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z475,Z4202,(R (R Z7836 u64 64) u128 128),Z475⟩,⟨Z1359,(R Z4992 u91 91),Z1359,Z1359⟩,⟨Z2217,Z5495,Z2217,Z2217⟩,⟨Z3012,(R (R Z6862 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R Z591 u16 16),Z4420,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1564 29),Z5101,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z5599,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3417,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),(R u1 Z40 1)⟩,⟨(R u20 Z998 20),Z4587,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1850,Z5230,Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R (R Z5725 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4088,(R (R Z7732 u64 64) u128 128),(R u72 Z286 72)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z4915,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u45 Z2084 45),Z5430,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2837 u103 103),(R (R Z6749 u16 16) u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z501,Z4227,Z501,Z501⟩,⟨(R u20 Z1415 20),Z5012,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2241,(R (R (R Z5524 u39 39) u91 91) u103 103),Z2241,Z2241⟩,⟨(R u124 Z3080 124),Z6952,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4445,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5121,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2424 109),Z5621,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3467,Z7353,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,Z7532,(R u1 Z101 1)⟩,⟨Z1065,Z4608,Z1065,Z1065⟩,⟨(R Z1894 u39 39),(R (R (R Z5250 u39 39) u91 91) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2693 49),Z5754,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u72 Z331 72),Z4120,Z7759,(R u72 Z331 72)⟩,⟨Z1310,Z4936,Z1310,Z1310⟩,⟨(R Z2158 u46 46),(R Z5448 u91 91),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2887 u128 128),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z522,Z4320,Z522,Z522⟩,⟨(R u29 Z1473 29),Z5036,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2272,Z5544,Z2272,Z2272⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7078 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4476 u91 91),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1735,Z5143,Z1735,Z1735⟩,⟨(R (R Z2487 u80 80) u128 128),Z5649,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3578,(R (R Z7408 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3875,Z7582,(R u72 Z172 72)⟩,⟨Z1120,(R (R Z4647 u39 39) u103 103),Z1120,Z1120⟩,⟨(R Z1949 u46 46),Z5270,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2751 62),(R (R Z5791 u39 39) u103 103),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4160 u39 39) u103 103),Z7797,(R u1 Z408 1)⟩,⟨Z1343,Z4970,Z1343,Z1343⟩,⟨Z2185,Z5469,Z2185,Z2185⟩,⟨(R u62 Z2952 62),Z6836,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z563 u91 91),Z4347,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5064,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u124 Z2288 124),Z5567,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3319,(R (R Z7194 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z894 20),(R Z4511 u91 91),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1800,(R (R Z5167 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2515 113),(R Z5673 u91 91),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,(R (R Z7444 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R u65 Z23 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z4555,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1831,Z5216,Z1831,Z1831⟩,⟨Z2574,Z5708,Z2574,Z2574⟩⟩,⟨⟨Z264,Z4066,(R (R Z7704 u64 64) u128 128),Z264⟩,⟨Z1187,Z4696,Z1187,Z1187⟩,⟨(R Z2056 u8 8),Z5302,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2805,(R (R Z5831 u39 39) u103 103),Z2805,Z2805⟩⟩,⟨⟨Z483,(R Z4208 u91 91),(R (R Z7850 u64 64) u128 128),Z483⟩,⟨Z1370,(R Z4996 u91 91),Z1370,Z1370⟩,⟨Z2223,Z5505,Z2223,Z2223⟩,⟨Z3018,Z6869,Z3018,Z3018⟩⟩,⟨⟨Z599,Z4426,Z599,Z599⟩,⟨(R u29 Z1568 29),Z5106,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,Z5603,Z2382,Z2382⟩,⟨Z3433,Z7315,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,Z7490,(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R (R Z4591 u39 39) u103 103),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1857,Z5236,Z1857,Z1857⟩,⟨Z2628,(R (R Z5731 u39 39) u103 103),Z2628,Z2628⟩⟩,⟨⟨Z290,Z4095,Z7736,Z290⟩,⟨(R u24 (R u20 Z1214 20) 24),Z4922,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R u109 Z2115 109),Z5434,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,Z6772,Z2843,Z2843⟩⟩,⟨⟨Z505,Z4231,Z505,Z505⟩,⟨(R u20 Z1421 20),Z5017,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2246,(R Z5528 u91 91),Z2246,Z2246⟩,⟨(R u124 Z3087 124),(R (R Z6991 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4449,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5127 u91 91),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z5627 u39 39) u103 103),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3512,Z7371,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R (R Z7538 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),(R (R Z4621 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),(R Z5254 u91 91),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z343,Z4124,Z7770,Z343⟩,⟨Z1321,Z4956,Z1321,Z1321⟩,⟨Z2164,Z5454,Z2164,Z2164⟩,⟨(R (R Z2891 u88 88) u128 128),Z6800,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z536,Z4326,Z536,Z536⟩,⟨(R u93 Z1486 93),Z5042,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2276 124),(R (R Z5551 u39 39) u103 103),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3211,(R (R Z7106 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R Z4483 u39 39) u91 91) u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1750,(R (R Z5149 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u49 Z2502 49),(R Z5656 u91 91),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3595,(R (R Z7415 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3879,Z7602,(R u72 Z180 72)⟩,⟨(R Z1142 u88 88),Z4652,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1962,(R (R Z5277 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2763,Z5797,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z440 65),Z4168,(R (R Z7807 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1347,Z4974,Z1347,Z1347⟩,⟨Z2189,Z5475,Z2189,Z2189⟩,⟨(R u62 Z2965 62),Z6841,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z568,Z4356,Z568,Z568⟩,⟨(R u93 Z1527 93),Z5068,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2306 45),Z5573,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R (R Z7198 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z926,Z4517,Z926,Z926⟩,⟨(R Z1814 u103 103),Z5173,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2519 113),(R Z5679 u91 91),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3671,(R (R Z7448 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7472 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z990 20) 24),Z4563,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1835,Z5222,Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z5713,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4075 u91 91),Z7712,(R u72 Z275 72)⟩,⟨(R Z1195 u88 88),Z4906,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2070,(R Z5419 u91 91),Z2070,Z2070⟩,⟨Z2818,Z5842,Z2818,Z2818⟩⟩,⟨⟨Z491,Z4216,Z491,Z491⟩,⟨Z1381,Z5002,Z1381,Z1381⟩,⟨Z2232,Z5512,Z2232,Z2232⟩,⟨(R u124 Z3026 124),(R (R Z6880 u64 64) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z606,Z4431,Z606,Z606⟩,⟨(R u93 Z1583 93),Z5110,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),(R (R Z5609 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3454,Z7323,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R (R Z7500 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4596,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1862,Z5240,Z1862,Z1862⟩,⟨Z2660,Z5737,Z2660,Z2660⟩⟩,⟨⟨Z298,Z4100,Z7743,Z298⟩,⟨(R u29 Z1255 29),Z4926,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z5438,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,(R (R Z6782 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z509,Z4240,Z509,Z509⟩,⟨(R u20 Z1430 20),Z5023,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2253,(R (R Z5534 u39 39) u103 103),Z2253,Z2253⟩,⟨(R u124 Z3094 124),(R (R Z7030 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4455,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5132 u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5633,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3559,(R (R Z7387 u64 64) u128 128),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R (R Z7551 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u24 Z1098 24),(R (R Z4627 u39 39) u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1931,(R (R Z5260 u39 39) u103 103),Z1931,Z1931⟩,⟨Z2734,Z5768,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z386 72),Z4140,Z7777,(R u72 Z386 72)⟩,⟨Z1328,Z4960,Z1328,Z1328⟩,⟨Z2175,Z5458,Z2175,Z2175⟩,⟨(R u113 Z2921 113),Z6808,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z545,Z4336,Z545,Z545⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5050,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u124 Z2280 124),Z5555,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z3237 u61 61),(R (R Z7173 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4488 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5156,Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z5662 u91 91),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,(R (R Z7420 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3883,Z7612,(R u1 Z195 1)⟩,⟨Z1146,Z4659,Z1146,Z1146⟩,⟨Z1971,Z5284,Z1971,Z1971⟩,⟨Z2773,Z5806,Z2773,Z2773⟩⟩,⟨⟨(R Z455 u77 77),Z4176,(R (R Z7816 u64 64) u128 128),(R Z455 u77 77)⟩,⟨Z1351,Z4980,Z1351,Z1351⟩,⟨Z2199,(R (R Z5482 u39 39) u103 103),Z2199,Z2199⟩,⟨Z2982,Z6848,Z2982,Z2982⟩⟩,⟨⟨Z575,(R Z4373 u91 91),Z575,Z575⟩,⟨(R u93 Z1532 93),Z5089,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2315 109),Z5583,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,Z7221,Z3337,Z3337⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4522 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,Z5179,Z1819,Z1819⟩,⟨(R u49 Z2528 49),(R (R (R Z5683 u39 39) u91 91) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3691,(R (R Z7453 u16 16) u80 80),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R (R Z7458 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z936,Z4528,Z936,Z936⟩,⟨Z1824,Z5209,Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R Z5692 u91 91),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4051,(R (R Z7626 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u24 Z1152 24),Z4676,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1976,(R (R Z5291 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2783,(R (R Z5818 u39 39) u103 103),Z2783,Z2783⟩⟩,⟨⟨Z470,Z4195,(R (R Z7826 u64 64) u128 128),Z470⟩,⟨Z1356,Z4986,Z1356,Z1356⟩,⟨Z2212,Z5490,Z2212,Z2212⟩,⟨(R Z2997 u126 126),(R (R Z6855 u64 64) u128 128),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4402,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1555 29),Z5095,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),(R Z5594 u91 91),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3384,(R (R Z7300 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),(R u65 Z32 65)⟩,⟨(R u24 (R u20 Z995 20) 24),Z4575,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1845,(R (R Z5227 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z5720,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,Z4084,Z7724,Z283⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4911,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u72 Z2075 72),Z5425,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R Z2834 u103 103),Z5859,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z498,(R (R Z4224 u39 39) u103 103),Z498,Z498⟩,⟨Z1386,Z5007,Z1386,Z1386⟩,⟨Z2238,(R Z5521 u91 91),Z2238,Z2238⟩,⟨Z3037,(R (R Z6939 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4439 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1606,Z5117,Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R (R Z5617 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3462,Z7345,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,Z7524,(R u65 Z71 65)⟩,⟨Z1042,Z4604,Z1042,Z1042⟩,⟨Z1868,(R Z5247 u91 91),Z1868,Z1868⟩,⟨(R u124 Z2671 124),Z5746,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4108,(R (R Z7753 u64 64) u128 128),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1299 93),Z4931,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2152,(R Z5445 u91 91),Z2152,Z2152⟩,⟨Z2869,(R (R Z6787 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z517,Z4317,Z517,Z517⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R Z5031 u39 39) u103 103),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨Z2269,Z5541,Z2269,Z2269⟩,⟨(R u124 Z3102 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4469 u91 91),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5140 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),Z5642,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3572,(R (R Z7404 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R (R Z7566 u64 64) u128 128),Z141⟩,⟨(R u24 Z1108 24),(R (R Z4635 u39 39) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,Z5267,Z1943,Z1943⟩,⟨(R u62 Z2748 62),Z5785,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4156,Z7787,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1336,(R Z4967 u91 91),Z1336,Z1336⟩,⟨Z2182,(R (R Z5465 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u113 Z2939 113),Z6829,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z560,Z4342,Z560,Z560⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5061 u91 91),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u124 Z2285 124),(R (R Z5562 u39 39) u103 103),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3263 u125 125),(R (R Z7191 u16 16) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4498 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,Z5164,Z1762,Z1762⟩,⟨(R u113 Z2512 113),(R Z5668 u91 91),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,(R (R Z7438 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R (R Z7462 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z962,Z4549,Z962,Z962⟩,⟨Z1828,Z5213,Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R Z5698 u91 91),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z4062,Z7694,Z247⟩,⟨Z1161,Z4690,Z1161,Z1161⟩,⟨Z2044,Z5297,Z2044,Z2044⟩,⟨Z2787,(R (R Z5824 u39 39) u103 103),Z2787,Z2787⟩⟩,⟨⟨Z476,Z4203,(R (R Z7839 u64 64) u128 128),Z476⟩,⟨Z1363,(R Z4993 u91 91),Z1363,Z1363⟩,⟨Z2218,Z5498,Z2218,Z2218⟩,⟨Z3015,Z6863,Z3015,Z3015⟩⟩,⟨⟨Z593,(R Z4422 u91 91),Z593,Z593⟩,⟨(R u29 Z1565 29),(R Z5103 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),(R (R Z5600 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3424,Z7309,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),(R u1 Z42 1)⟩,⟨(R u20 Z999 20),Z4588,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1853,Z5231,Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R (R Z5726 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4090 u39 39) u103 103),Z7733,(R u72 Z287 72)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z4916,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u45 Z2095 45),(R Z5431 u91 91),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2838 u103 103),(R (R Z6764 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z502,Z4228,Z502,Z502⟩,⟨Z1416,(R (R Z5013 u39 39) u103 103),Z1416,Z1416⟩,⟨Z2242,(R Z5525 u91 91),Z2242,Z2242⟩,⟨(R u124 Z3081 124),(R (R Z6958 u64 64) u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z671,Z4446,Z671,Z671⟩,⟨(R (R Z1655 u80 80) u128 128),Z5122,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2433 u103 103),Z5624,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3489,Z7356,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,Z7533,(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),Z4618,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z5251 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z5755,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4121,(R (R Z7762 u64 64) u128 128),(R u72 Z332 72)⟩,⟨Z1311,Z4952,Z1311,Z1311⟩,⟨(R Z2159 u46 46),(R Z5449 u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6793,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z524,(R Z4322 u91 91),Z524,Z524⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5037,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2273,Z5545,Z2273,Z2273⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4478 u91 91),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1736,Z5144,Z1736,Z1736⟩,⟨(R u49 Z2493 49),(R Z5653 u91 91),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3589,(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3876,(R (R Z7587 u64 64) u128 128),(R u72 Z174 72)⟩,⟨Z1128,(R (R Z4648 u39 39) u103 103),Z1128,Z1128⟩,⟨(R Z1950 u46 46),Z5271,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2752 62),(R (R Z5792 u39 39) u103 103),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4162,(R (R Z7802 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1344,(R (R Z4971 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2186,Z5472,Z2186,Z2186⟩,⟨(R u62 Z2953 62),(R (R Z6838 u64 64) u128 128),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z564 u91 91),Z4350,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1508 29),(R (R Z5065 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2290,Z5568,Z2290,Z2290⟩,⟨Z3320,(R (R Z7195 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z897 20),(R Z4512 u91 91),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1811,(R (R Z5168 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2516 113),(R Z5674 u91 91),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3652,(R (R Z7445 u16 16) u80 80),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7468 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z985 u84 84),Z4556,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1832,Z5217,Z1832,Z1832⟩,⟨Z2575,(R (R Z5709 u39 39) u103 103),Z2575,Z2575⟩⟩,⟨⟨Z265,Z4070,Z7705,Z265⟩,⟨Z1190,Z4718,Z1190,Z1190⟩,⟨Z2067,Z5303,Z2067,Z2067⟩,⟨(R Z2810 u39 39),(R (R Z5834 u39 39) u103 103),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z486,Z4211,(R (R Z7851 u64 64) u128 128),Z486⟩,⟨Z1374,(R Z4997 u91 91),Z1374,Z1374⟩,⟨Z2224,(R Z5509 u91 91),Z2224,Z2224⟩,⟨Z3019,Z6870,Z3019,Z3019⟩⟩,⟨⟨Z600,Z4427,Z600,Z600⟩,⟨(R u29 Z1569 29),(R (R Z5107 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),Z5604,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,Z7318,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,Z7494,(R u65 Z63 65)⟩,⟨(R u20 Z1003 20),(R (R Z4592 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1858,Z5237,Z1858,Z1858⟩,⟨(R u20 Z2647 20),Z5732,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z291,Z4096,(R (R Z7740 u64 64) u128 128),Z291⟩,⟨(R u24 Z1216 24),Z4923,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2116 109),(R (R Z5435 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2844 24),(R (R Z6778 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z506,Z4232,Z506,Z506⟩,⟨(R u20 Z1424 20),Z5020,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2247,(R Z5531 u91 91),Z2247,Z2247⟩,⟨(R u124 Z3088 124),Z7010,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z714,Z4450,Z714,Z714⟩,⟨Z1659,(R Z5129 u91 91),Z1659,Z1659⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z5628 u39 39) u103 103),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3521,Z7380,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,Z7546,(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),(R (R Z4622 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R Z5257 u91 91),Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R (R Z5763 u39 39) u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4130,Z7771,(R Z352 u103 103)⟩,⟨Z1322,Z4957,Z1322,Z1322⟩,⟨Z2166,Z5455,Z2166,Z2166⟩,⟨(R (R Z2892 u88 88) u128 128),Z6803,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z539,Z4327,Z539,Z539⟩,⟨(R u93 Z1489 93),Z5043,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2277,Z5552,Z2277,Z2277⟩,⟨(R (R Z3232 u61 61) u64 64),Z7154,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4484 u39 39) u91 91) u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1751,Z5150,Z1751,Z1751⟩,⟨(R u49 Z2504 49),(R Z5657 u91 91),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3596,(R (R Z7417 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z182,Z3880,(R (R Z7604 u64 64) u128 128),Z182⟩,⟨(R Z1143 u88 88),Z4654,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1963,Z5279,Z1963,Z1963⟩,⟨Z2764,Z5798,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z441 65),Z4170,Z7808,(R u65 Z441 65)⟩,⟨Z1348,Z4975,Z1348,Z1348⟩,⟨Z2193,Z5476,Z2193,Z2193⟩,⟨(R Z2970 u60 60),Z6842,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z569,Z4366,Z569,Z569⟩,⟨(R u93 Z1528 93),Z5069,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z5576,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3326,(R (R Z7199 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z927,Z4519,Z927,Z927⟩,⟨Z1815,Z5174,Z1815,Z1815⟩,⟨(R u113 Z2521 113),(R (R (R Z5680 u39 39) u91 91) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3675,(R (R Z7449 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R u65 Z28 65)⟩,⟨(R u20 Z991 20),Z4564,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1836,(R Z5223 u91 91),Z1836,Z1836⟩,⟨Z2600,Z5716,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z276 72),(R Z4076 u91 91),Z7715,(R u72 Z276 72)⟩,⟨(R Z1196 u88 88),Z4907,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u72 Z2071 72),Z5420,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2820,Z5846,Z2820,Z2820⟩⟩,⟨⟨Z492,Z4218,Z492,Z492⟩,⟨Z1382,Z5003,Z1382,Z1382⟩,⟨Z2233,(R (R Z5513 u39 39) u103 103),Z2233,Z2233⟩,⟨(R u124 Z3028 124),(R (R Z6882 u64 64) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z607,Z4432,Z607,Z607⟩,⟨(R u93 Z1593 93),Z5111,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z5610,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,Z7324,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,Z7515,(R u65 Z67 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4597,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1863,Z5241,Z1863,Z1863⟩,⟨(R u124 Z2662 124),Z5738,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z300,Z4102,(R (R Z7747 u64 64) u128 128),Z300⟩,⟨(R u29 Z1261 29),Z4927,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2133,Z5439,Z2133,Z2133⟩,⟨(R u24 Z2853 24),(R (R Z6783 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z510,Z4250,Z510,Z510⟩,⟨Z1451,Z5025,Z1451,Z1451⟩,⟨Z2255,Z5535,Z2255,Z2255⟩,⟨(R u124 Z3098 124),Z7055,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4456,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5133 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2466,Z5634,Z2466,Z2466⟩,⟨Z3564,(R (R Z7391 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,(R (R Z7556 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u24 Z1099 24),(R (R Z4628 u39 39) u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1934,Z5261,Z1934,Z1934⟩,⟨(R u62 Z2736 62),Z5770,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4142 u91 91),(R (R Z7781 u64 64) u128 128),(R u72 Z392 72)⟩,⟨Z1329,Z4961,Z1329,Z1329⟩,⟨Z2176,Z5459,Z2176,Z2176⟩,⟨(R u113 Z2927 113),Z6811,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z547,(R (R Z4338 u39 39) u103 103),Z547,Z547⟩,⟨Z1500,Z5053,Z1500,Z1500⟩,⟨Z2281,Z5558,Z2281,Z2281⟩,⟨(R (R Z3258 u125 125) u128 128),Z7174,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4491 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,(R (R Z5157 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z5663 u91 91),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3885,Z7613,(R u1 Z206 1)⟩,⟨(R Z1147 u88 88),Z4660,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1972,(R (R Z5285 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2776,Z5807,Z2776,Z2776⟩⟩,⟨⟨Z459,Z4186,Z7818,Z459⟩,⟨Z1352,Z4981,Z1352,Z1352⟩,⟨Z2205,(R (R Z5483 u39 39) u103 103),Z2205,Z2205⟩,⟨(R u124 Z2986 124),Z6849,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z579,(R Z4374 u91 91),Z579,Z579⟩,⟨(R u93 Z1534 93),(R Z5090 u91 91),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2318 109),(R Z5587 u91 91),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R (R Z7286 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4523 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1820,Z5182,Z1820,Z1820⟩,⟨(R u49 Z2530 49),(R (R (R Z5686 u39 39) u91 91) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3704,(R (R Z7454 u16 16) u80 80),Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41568 ok41568)
