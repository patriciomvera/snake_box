import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 17181212708) (lf 57349)) (node (lf 61026049777679) (lf 963886881576763476) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 963882476215304232) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 112434676557187077582389300) (lf 1130504670667014152) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9740205152082650513412) (lf 116553870237726) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135802505322663) (lf 1144009971319816220) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 7379517380278345973806) (lf 1810635) (lf 1810635)) (node (lf 1693419988264484920) (lf 16845537300) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 46731190509587) (lf 107213927071788) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362592311) (lf 819750793317302302) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 9298077846437966217268) (lf 7315693605) (lf 7315693605)) (node (lf 3416479) (lf 1062957274601717828) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 1116992771199516707) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1117010363385823262) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 117654187327552) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440961) (lf 1130538762373087342) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 13086867491) (lf 8560226100085774745656) (lf 1335443)) (node (lf 532521) (lf 138549404860512) (lf 532521) (lf 532521)) (node (lf 1728595) (lf 1135043453861691432) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 1130534357481406472) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1155085) (lf 95660598951971) (lf 1155085) (lf 1155085)) (node (lf 66524816023605) (lf 112155286831132) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553297895628) (lf 900815588220796974) (lf 138553297895628) (lf 138553297895628)) (node (lf 1153058410180968632) (lf 891802896575283236) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 30238650327047) (lf 900815593925050414) (lf 30238650327047) (lf 30238650327047)) (node (lf 614467) (lf 954862082686615582) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 100062001102902) (lf 7047274567) (lf 7047274567)) (node (lf 3244303) (lf 1130533262130511942) (lf 3244303) (lf 3244303))) (node (node (lf 1035923583015338118) (lf 116553870237760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 94564442800168) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960495) (lf 1117002666804363336) (lf 7449960495) (lf 7449960495)) (node (lf 3457357) (lf 101164197019656) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 4496818204) (lf 1153049061109858372) (lf 13221568645)) (node (lf 64325255864357) (lf 116553869934620) (lf 64325255864357) (lf 64325255864357)) (node (lf 1531287650685304852) (lf 819749694476828716) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 69826975031351) (lf 1044920335097200652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 25840603750411) (lf 112161125400616) (lf 25840603750411) (lf 25840603750411)) (node (lf 94905178124558540946620442) (lf 6443089948) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 193520556818512) (lf 9298113871936450363438) (lf 193520556818512) (lf 193520556818512)) (node (lf 139104664527069) (lf 11141341222) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1515657) (lf 98960341893155) (lf 1515657) (lf 1515657)) (node (lf 125908377215173) (lf 112155286831134) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 9150539923744552026166) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 1107999867945271376) (lf 3473695) (lf 3473695))) (node (node (lf 1400875) (lf 139646432968739) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 98960341893160) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976937) (lf 1135019264605683788) (lf 7449976937) (lf 7449976937)) (node (lf 3490139) (lf 1153049057083326472) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617434119) (lf 94568939094046) (lf 1153049061915164752) (lf 2617434119)) (node (lf 1499191) (lf 138546786926620) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 918828887218683948) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310323383) (lf 891797947900542990) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14026924169) (lf 138551552344104) (lf 14026924169) (lf 14026924169)) (node (lf 9224227824150015983770) (lf 116553870016542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 918833285130879028) (lf 1990887) (lf 1990887)) (node (lf 9445881521099197104318) (lf 16845832248) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86441664369572064459407374) (lf 1135006073083625524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 127008023060679) (lf 954875276826345502) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 963882476215304256) (lf 1925227) (lf 1925227)) (node (lf 3244337) (lf 2097403) (lf 3244337) (lf 3244337))) (node (node (lf 130303739125925) (lf 112163272900684) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 112155286831144) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 1135024762163822678) (lf 16577880243) (lf 16577880243)) (node (lf 3375473) (lf 134150351650836) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548871) (lf 3506557) (lf 9002839861568947552294) (lf 548871)) (node (lf 1071961176664260774) (lf 1117009263874179139) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523156041) (lf 1144026463994478632) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664576213) (lf 936833943771676680) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1122439) (lf 13087014942) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651925142) (lf 963869282075574300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 819750796135940142) (lf 1827019) (lf 1827019)) (node (lf 141303956300009) (lf 747682760361295894) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10182981059645083369476) (lf 94568939520044) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309023) (lf 95662746484766) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 954862083492184116) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 1098986071620747332) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 1144014369366499382) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532530700077023300) (lf 139646433230878) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 139104127590605) (lf 136347495694400) (lf 139104127590605) (lf 139104127590605)) (node (lf 3178821) (lf 140753864188020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 4496539676) (lf 1153049060304551992) (lf 872488965)) (node (lf 7717969971) (lf 1144050657881211000) (lf 7717969971) (lf 7717969971)) (node (lf 14430150867) (lf 783720897457799212) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040562678857908) (lf 698139315498287116) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 42333143932933) (lf 98966985670696) (lf 42333143932933) (lf 42333143932933)) (node (lf 11511308769138242388008) (lf 6442975260) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8523620447) (lf 9371846805035894243374) (lf 8523620447) (lf 8523620447)) (node (lf 1007723) (lf 1044925281758674980) (lf 1007723) (lf 1007723))) (node (node (lf 10256777044238822162438) (lf 918841538044854318) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1663171) (lf 1135006070465789982) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 7527172402059630149686) (lf 7986798663) (lf 7986798663)) (node (lf 3211543) (lf 1107994370387132486) (lf 3211543) (lf 3211543))) (node (node (lf 22542605918217) (lf 117660831105088) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 819750793317302312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735087) (lf 9150548940839411433544) (lf 8523735087) (lf 8523735087)) (node (lf 3277139) (lf 107761266884616) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074183301) (lf 5235040284) (lf 129755660517446) (lf 11074183301)) (node (lf 93091568025198314593337364) (lf 139646432690204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 9371765739143089799212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538391) (lf 1130534357749841932) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 43432789794823) (lf 116559171977256) (lf 43432789794823) (lf 43432789794823)) (node (lf 1548443) (lf 117654187327516) (lf 1548443) (lf 1548443)) (node (lf 827427) (lf 1135002771931267118) (lf 827427) (lf 827427)) (node (lf 9445872513899808129212) (lf 1062940781927301158) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 253979) (lf 900818886352986164) (lf 253979) (lf 253979)) (node (lf 8412670172896167502018) (lf 6442975262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121032745) (lf 9298276005921082507318) (lf 8121032745) (lf 8121032745)) (node (lf 3195173) (lf 16846225512) (lf 3195173) (lf 3195173))) (node (node (lf 11611234443) (lf 918844280247222307) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 963869282075574312) (lf 59928820162629) (lf 59928820162629)) (node (lf 909417) (lf 117654187327566) (lf 909417) (lf 909417)) (node (lf 3440993) (lf 6125057700878335901710) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208302727) (lf 98960543219742) (lf 1153055658985029712) (lf 11208302727)) (node (lf 65424633258007) (lf 94562295316508) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 94564443078700) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957968232630) (lf 1044920335231418382) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1712269) (lf 783720904101576748) (lf 1712269) (lf 1712269)) (node (lf 4362575901) (lf 138546786926622) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 98962489475124) (lf 1925315) (lf 1925315)) (node (lf 141304291885304) (lf 1071957876786708536) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 352291) (lf 100060054945846) (lf 352291) (lf 352291)) (node (lf 1035945575462789314) (lf 1144026463994478622) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 1144026463994478656) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 1130534363923857512) (lf 3424565) (lf 3424565))) (node (node (lf 130304812884109) (lf 112163273048140) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 6442975272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528306159701) (lf 1144050653250650208) (lf 66528306159701) (lf 66528306159701)) (node (lf 3506547) (lf 107762206408726) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 17181229094) (lf 1138821)) (node (lf 8781505959233624260750) (lf 117660831187030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465225) (lf 116554675683368) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 10402988040) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1646729) (lf 138549404860446) (lf 1646729) (lf 1646729)) (node (lf 1515577) (lf 100059853537308) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 95662746632238) (lf 2056403) (lf 2056403)) (node (lf 141303956283577) (lf 1044920335768289302) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14295408773) (lf 1116999921515298860) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 1116988373152940062) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 1144013269855109172) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 936857584546742342) (lf 3227913) (lf 3227913))) (node (node (lf 88858040197222780681601030) (lf 109964249595968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614661) (lf 783720896249823272) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598604) (lf 1144050653250650176) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162439) (lf 82472499068936) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 94562496643100) (lf 108864805060676) (lf 1409392645)) (node (lf 16308936883) (lf 94560953024540) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 7822203208151649861676) (lf 14430134419) (lf 14430134419)) (node (lf 69827109511255) (lf 1130494775330652172) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11610988683) (lf 100066497314856) (lf 11610988683) (lf 11610988683)) (node (lf 16711622837) (lf 918844280247222300) (lf 16711622837) (lf 16711622837)) (node (lf 6376054815) (lf 9150503890549486485550) (lf 6376054815) (lf 6376054815)) (node (lf 2056427) (lf 1107975678689460260) (lf 2056427) (lf 2056427))) (node (node (lf 14429642887) (lf 963877534318641198) (lf 14429642887) (lf 14429642887)) (node (lf 55531042086981) (lf 918834384642424862) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 9298059833138968330294) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 16846028880) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241161) (lf 13087014976) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 95662746484776) (lf 5302231115) (lf 5302231115)) (node (lf 140203773485231) (lf 9298276015816687157320) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424597) (lf 9076734907762302648328) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 6442999836) (lf 1153049061244076102) (lf 1105927)) (node (lf 134702591025317) (lf 100059182333980) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653250196) (lf 954857684640202796) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672183) (lf 140754333827084) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9961593105863866925062) (lf 10939531304) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564827) (lf 1144052852273938460) (lf 1564827) (lf 1564827)) (node (lf 942147) (lf 9372080992216517935150) (lf 942147) (lf 942147)) (node (lf 14093884496544902398014) (lf 1107976778201088038) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1279038238836817932) (lf 954862087988478004) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630279) (lf 918844280247222302) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 954873077803057216) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162407) (lf 15973179502) (lf 3162407) (lf 3162407))) (node (node (lf 8633859947400709554314) (lf 963880284506996808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124497688531386436) (lf 1144013269854748712) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893009) (lf 1135043453861691470) (lf 893009) (lf 893009)) (node (lf 3539297) (lf 108861181181966) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355835527) (lf 4295254046) (lf 17181868148) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 819750793317302300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 1116987273641721900) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 140754333843470) (lf 2039929) (lf 2039929))) (node (node (lf 3422740499) (lf 819749693805658147) (lf 3422740499) (lf 3422740499)) (node (lf 8389107765) (lf 94562295316510) (lf 8389107765) (lf 8389107765)) (node (lf 8929278100447367282850) (lf 7527172400960118521908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 1130512371275055172) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 100060793061411) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 136347495546910) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 136347495546944) (lf 1941613) (lf 1941613)) (node (lf 3178809) (lf 140753058881640) (lf 3178809) (lf 3178809))) (node (node (lf 1062952877763674252) (lf 116561319460942) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523106831) (lf 918844280247222312) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867093) (lf 130852286586990) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309943) (lf 8560036937906308562980) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1153029269094957112) (lf 1335431)) (node (lf 532527) (lf 1135024766928781398) (lf 532527) (lf 532527)) (node (lf 6510223437) (lf 1144031961552699432) (lf 6510223437) (lf 6510223437)) (node (lf 139104664461525) (lf 1130531058946473992) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2885804043) (lf 139651063988254) (lf 2885804043) (lf 2885804043)) (node (lf 35737953558569) (lf 1116992771199516700) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956932425629850) (lf 1116988373153087534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812360888) (lf 747687708499165220) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 878300895061114926) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 98960341893150) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 918834384642506806) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 16845946950) (lf 3195149) (lf 3195149))) (node (node (lf 127005875364007) (lf 10939383872) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 900814488306286632) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413527748780) (lf 9371864833728054919240) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3342663) (lf 6789149491433807593480) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 95662008287260) (lf 127556503011396) (lf 4630683653)) (node (lf 1482805) (lf 4295213084) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 9297942734051098345516) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 891797947766325260) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13758734477) (lf 4496818216) (lf 13758734477) (lf 13758734477)) (node (lf 499739) (lf 112156629106716) (lf 499739) (lf 499739)) (node (lf 17114587351) (lf 95663954706478) (lf 17114587351) (lf 17114587351)) (node (lf 1711436586065690684) (lf 1130511269750145062) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1237129) (lf 1135002771930857507) (lf 1237129) (lf 1237129)) (node (lf 97926681115941660810297348) (lf 1116992771199516702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 100062001217590) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 1130533262801600592) (lf 3522845) (lf 3522845))) (node (node (lf 3825541129) (lf 138546787123235) (lf 3825541129) (lf 3825541129)) (node (lf 99740291179273090748661770) (lf 1116988373152940072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407344877742) (lf 1144026463994495052) (lf 131407344877742) (lf 131407344877742)) (node (lf 3539287) (lf 130851011411976) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4764803079) (lf 139651063988252) (lf 134154378182736) (lf 4764803079)) (node (lf 9002857885867424759956) (lf 5234819100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 1135001672419377196) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 747682759824424974) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9597722761) (lf 136350381572136) (lf 9597722761) (lf 9597722761)) (node (lf 2056371) (lf 100059182333982) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 7822239241346715402292) (lf 1990885) (lf 1990885)) (node (lf 141304358887647) (lf 891813891691561016) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10551816850382935736334) (lf 98962489376803) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 56630687948871) (lf 1117002666804314142) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108541542600) (lf 1135017065582231616) (lf 128108541542600) (lf 128108541542600)) (node (lf 3326247) (lf 16375570548) (lf 3326247) (lf 3326247))) (node (node (lf 3020201997) (lf 1135017065582231619) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323589) (lf 100062001020968) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986896979) (lf 1135023662652194900) (lf 7986896979) (lf 7986896979)) (node (lf 3342691) (lf 8707601874500905631764) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7305658333200028598407) (lf 112163272884254) (lf 1153055660595642472) (lf 7305658333200028598407)) (node (lf 135802102669479) (lf 954858784151683100) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 9372080991117006307372) (lf 680011) (lf 680011)) (node (lf 66528306077753) (lf 882790749048438804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 900827139401121836) (lf 14161436819) (lf 14161436819)) (node (lf 12685058221) (lf 94564442800158) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 9298059832039456702516) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 13154345028) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 963877534855512118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 1117009263874179102) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501029) (lf 116554675683392) (lf 8389501029) (lf 8389501029)) (node (lf 3391803) (lf 1130537662727225452) (lf 3391803) (lf 3391803))) (node (node (lf 3154436111) (lf 138546787237923) (lf 3154436111) (lf 3154436111)) (node (lf 61028197556239) (lf 1135017065582231592) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528305913909) (lf 1130493675550572552) (lf 66528305913909) (lf 66528305913909)) (node (lf 3506553) (lf 108862657576996) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 1153049058962374692) (lf 90117)) (node (lf 131403384971431) (lf 116559172075604) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 112156629106728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028083) (lf 882790748243132424) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9740205152082650513412) (lf 116561319460894) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968320663) (lf 819754091852234780) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 819750794927980590) (lf 2056413) (lf 2056413)) (node (lf 1693419988130267192) (lf 1044920335634071572) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 29139004465157) (lf 954857684640038947) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592303) (lf 95661806960670) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 98962489589812) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 1130533261996294212) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565637) (lf 1116999922186387510) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 1135024762163740702) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639757) (lf 1117010363385823296) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506497) (lf 140753461534830) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 116559171977283) (lf 1153035866164822072) (lf 1597587)) (node (lf 1369129474180087848) (lf 139651063988320) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 5839167571) (lf 1144050653250650152) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040563618513076) (lf 140747891343368) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 24740957888523) (lf 95668450738216) (lf 24740957888523) (lf 24740957888523)) (node (lf 66524279119913) (lf 5235015708) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 900815589428756526) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 1130512369127571492) (lf 1024123) (lf 1024123))) (node (node (lf 47830836371463) (lf 900815587818102830) (lf 47830836371463) (lf 47830836371463)) (node (lf 680003) (lf 963869282075574302) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1116992771199598646) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 1071965573368102982) (lf 3178773) (lf 3178773))) (node (node (lf 1035927981061849222) (lf 116561319460928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476249747652) (lf 1116987273641295912) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8523735143) (lf 1135017065582280776) (lf 8523735143) (lf 8523735143)) (node (lf 3490125) (lf 8560117987306438590472) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 13086752796) (lf 114362497499206) (lf 10000375941)) (node (lf 64325255864341) (lf 6442696732) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 819749696624312364) (lf 134705007206549) (lf 134705007206549)) (node (lf 113039213253971786519593046) (lf 1130531059214909452) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 43432789794827) (lf 112155286855720) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564861) (lf 138546787237916) (lf 1564861) (lf 1564861)) (node (lf 23623114832) (lf 963865984212058158) (lf 23623114832) (lf 23623114832)) (node (lf 9445872513900345131228) (lf 11141079078) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101165137297544) (lf 98966985769012) (lf 101165137297544) (lf 101165137297544)) (node (lf 117111478853765) (lf 5235015710) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 1116992771199860790) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 140751448268880) (lf 3490079) (lf 3490079))) (node (node (lf 7181033515) (lf 139648916504640) (lf 7181033515) (lf 7181033515)) (node (lf 1679437) (lf 900818886352863272) (lf 1679437) (lf 1679437)) (node (lf 7449976913) (lf 1144026463994642508) (lf 7449976913) (lf 7449976913)) (node (lf 3318163) (lf 1153055654153191432) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 107213926793246) (lf 8781713142954398154832) (lf 4764917767)) (node (lf 31339772796951) (lf 139646432772124) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 7822338316140471222316) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 1130512367651176462) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1712271) (lf 139646432993320) (lf 1712271) (lf 1712271)) (node (lf 1548349) (lf 117653515862046) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 98961281515572) (lf 1892547) (lf 1892547)) (node (lf 9408965512754617893054) (lf 1044936279022436408) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 1144013272338382900) (lf 1335331) (lf 1335331)) (node (lf 118210990497927) (lf 112156629106718) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 112156629106752) (lf 7315742795) (lf 7315742795)) (node (lf 3309873) (lf 1062977065811017832) (lf 3309873) (lf 3309873))) (node (node (lf 103915460010125) (lf 954875284275494988) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 5235015720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16309182643) (lf 1144031961552781398) (lf 16309182643) (lf 16309182643)) (node (lf 3408241) (lf 17181081620) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 3539325) (lf 1153022670817132582) (lf 548883)) (node (lf 1071952929991475342) (lf 1135023665269669972) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412365) (lf 6443089960) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576181) (lf 936823497538797576) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13490004103) (lf 136350381572126) (lf 13490004103) (lf 13490004103)) (node (lf 9076626847213796245654) (lf 98962489376796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 9150404811357684154414) (lf 2056415) (lf 2056415)) (node (lf 141303956299961) (lf 891797948437413910) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12147925139) (lf 107213927219244) (lf 12147925139) (lf 12147925139)) (node (lf 8523341879) (lf 954858784151683102) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 963869282746941492) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 1107993270875504708) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682161262724) (lf 1144021519950659638) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101532526851584983048) (lf 1135043453861691422) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 139104127590573) (lf 138546787385408) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195205) (lf 140753998405750) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 13086474268) (lf 1153051259327840312) (lf 1409359877)) (node (lf 92487031301390908245950482) (lf 1144052852273938467) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309199059) (lf 7379481350381815316524) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 1130484879725854732) (lf 2023543) (lf 2023543))) (node (node (lf 42334217805837) (lf 98960543219752) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639157) (lf 136347495432220) (lf 12416639157) (lf 12416639157)) (node (lf 6510338079) (lf 918829986730311726) (lf 6510338079) (lf 6510338079)) (node (lf 2072827) (lf 1062939682415673380) (lf 2072827) (lf 2072827))) (node (node (lf 12282159251) (lf 95668451000366) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 1144013269854748702) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 900819986267308086) (lf 7986798631) (lf 7986798631)) (node (lf 3277079) (lf 140750777180230) (lf 3277079) (lf 3277079))) (node (node (lf 3825541159) (lf 6442975267) (lf 3825541159) (lf 3825541159)) (node (lf 1044949476249747592) (lf 95661806960680) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449731119) (lf 9298122893429356281928) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 108860778528776) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221666949) (lf 13086867484) (lf 130855172161606) (lf 13221666949)) (node (lf 101716973740197) (lf 94560953106460) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364884) (lf 900814488306450476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775538359) (lf 1098963530625744908) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 43433863536647) (lf 116561319460904) (lf 43433863536647) (lf 43433863536647)) (node (lf 2056381) (lf 136347495694364) (lf 2056381) (lf 2056381)) (node (lf 843843) (lf 1144009971320225838) (lf 843843) (lf 843843)) (node (lf 9335178535360133824700) (lf 1071947981182058534) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269907) (lf 900827139937992756) (lf 1269907) (lf 1269907)) (node (lf 8412634141899923931268) (lf 136347495432222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047028777) (lf 9372080996614564446262) (lf 7047028777) (lf 7047028777)) (node (lf 3227941) (lf 15838961772) (lf 3227941) (lf 3227941))) (node (node (lf 15772000427) (lf 918844288233209928) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 98962489376808) (lf 44535388872717) (lf 44535388872717)) (node (lf 909393) (lf 136347495694414) (lf 909393) (lf 909393)) (node (lf 3473761) (lf 8781388847497343172622) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355786375) (lf 107214463729694) (lf 17181769832) (lf 13355786375)) (node (lf 65424633159703) (lf 963864884028997660) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 1135001672419491884) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 1062934733740933134) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1712265) (lf 878297596391964716) (lf 1712265) (lf 1712265)) (node (lf 8389140541) (lf 139646432772126) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 1116991671687970868) (lf 1925283) (lf 1925283)) (node (lf 17249059068) (lf 1107986673805738040) (lf 17249059068) (lf 17249059068))) (node (node (lf 417827) (lf 107214598045750) (lf 417827) (lf 417827)) (node (lf 963880284776317062) (lf 116553870327838) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726091) (lf 116553870327872) (lf 15906726091) (lf 15906726091)) (node (lf 3522869) (lf 1130537662458789992) (lf 3522869) (lf 3522869))) (node (node (lf 846771849111306380) (lf 1117004870861127756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 136347495432232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528306159669) (lf 1144052852273938528) (lf 66528306159669) (lf 66528306159669)) (node (lf 3195253) (lf 17181098006) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1153049059096592422) (lf 1204357)) (node (lf 385069) (lf 1117010363385823299) (lf 385069) (lf 385069)) (node (lf 6510223439) (lf 1135023662652096552) (lf 6510223439) (lf 6510223439)) (node (lf 136905641205973) (lf 9127813128) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1006739467) (lf 138546787147806) (lf 1006739467) (lf 1006739467)) (node (lf 35737953558581) (lf 918834384642424860) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 954858784151830574) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 1071941933532561430) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14295670933) (lf 1135001675037114412) (lf 14295670933) (lf 14295670933)) (node (lf 12819292335) (lf 1135002771930857502) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 9298276004821570879540) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 1130517868967493702) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 112161125400640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 810742494416699432) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598572) (lf 1144052852273938496) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3211591) (lf 1153003977105915912) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 107213926793244) (lf 114362363281476) (lf 2483134469)) (node (lf 12282388627) (lf 95660598870044) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7895990184446622285868) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 828747552983023628) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 13758472331) (lf 100060054863912) (lf 13758472331) (lf 13758472331)) (node (lf 136351858475188) (lf 109956397858844) (lf 136351858475188) (lf 136351858475188)) (node (lf 8523604047) (lf 9371864819434403758126) (lf 8523604047) (lf 8523604047)) (node (lf 2072701) (lf 140748495478820) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 95663954444323) (lf 14429905047) (lf 14429905047)) (node (lf 46734412128261) (lf 100060793061406) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257863) (lf 918834385984782390) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 1044949473161969744) (lf 3440925) (lf 3440925))) (node (node (lf 3825541157) (lf 136347495432227) (lf 3825541157) (lf 3825541157)) (node (lf 7181279307) (lf 954858784151683112) (lf 7181279307) (lf 7181279307)) (node (lf 140203773452463) (lf 112156629123148) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539285) (lf 1153035862943596552) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1006706695) (lf 13087014940) (lf 127557308317776) (lf 1006706695)) (node (lf 134702322458773) (lf 4295295004) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 963864884029161516) (lf 1761367) (lf 1761367)) (node (lf 136905775440087) (lf 698139315632504846) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11745222795) (lf 6442999848) (lf 11745222795) (lf 11745222795)) (node (lf 2056383) (lf 94560953106462) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 819754092523339828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544365527102) (lf 140748629696550) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279055281468424212) (lf 954862082686738484) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 47834058006599) (lf 109956397858846) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 963880277192015936) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211559) (lf 15972917358) (lf 3211559) (lf 3211559))) (node (node (lf 1417261) (lf 109964249792584) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 100059853537320) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 860241) (lf 963886874932985940) (lf 860241) (lf 860241)) (node (lf 3162467) (lf 114358739402766) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 4496818206) (lf 8781713156148537688168) (lf 11208417415)) (node (lf 101717107957927) (lf 95661806960668) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1135001672419639340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 738675560972320788) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570224147) (lf 94562295316515) (lf 5570224147) (lf 5570224147)) (node (lf 4094009373) (lf 94563234840606) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 900818886755680308) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 936856485035114564) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 954863187500105782) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 138546787237918) (lf 1646665) (lf 1646665)) (node (lf 8389501035) (lf 138546787237952) (lf 8389501035) (lf 8389501035)) (node (lf 3211577) (lf 140754334580840) (lf 3211577) (lf 3211577))) (node (node (lf 1062952877763625100) (lf 117660831105102) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806735) (lf 954873077803057192) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727597867061) (lf 698134917183275016) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408249) (lf 101166076067876) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597575) (lf 107213926793251) (lf 108863999754296) (lf 1597575)) (node (lf 4362444841) (lf 1144031961552699459) (lf 4362444841) (lf 4362444841)) (node (lf 6510223433) (lf 136347495694376) (lf 6510223433) (lf 6510223433)) (node (lf 139104664461493) (lf 1062934733338279944) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5033287691) (lf 94560953106467) (lf 5033287691) (lf 5033287691)) (node (lf 66524816023607) (lf 1135007169977434140) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832804045) (lf 1135002771931004974) (lf 14832804045) (lf 14832804045)) (node (lf 1153058410315284664) (lf 828752501791981604) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 30238650327059) (lf 95661806960675) (lf 30238650327059) (lf 30238650327059)) (node (lf 1597507) (lf 900818886352863262) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 100060793143350) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 1044943975603830854) (lf 3244301) (lf 3244301))) (node (node (lf 127005338427527) (lf 5235040320) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035269) (lf 918828887084204072) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 954873077803106376) (lf 1957999) (lf 1957999)) (node (lf 3457353) (lf 91268592222216) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 107214061027356) (lf 130855037943876) (lf 4630814725)) (node (lf 31339638579221) (lf 109955994861596) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 9371729710346070769708) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260759) (lf 1130512367516958732) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 112711552835717) (lf 13086752808) (lf 112711552835717) (lf 112711552835717)) (node (lf 1007677) (lf 1117004865827602460) (lf 1007677) (lf 1007677)) (node (lf 17047478486) (lf 1116988373153202222) (lf 17047478486) (lf 17047478486)) (node (lf 141304224719085) (lf 891803996086911014) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1515671) (lf 1144009971319816227) (lf 1515671) (lf 1515671)) (node (lf 97926681115943859833552900) (lf 1135007169977434142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1116992771199713334) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 1071971070926241872) (lf 3359007) (lf 3359007))) (node (node (lf 7046897705) (lf 138549404860480) (lf 7046897705) (lf 7046897705)) (node (lf 15772262603) (lf 1135002771930857512) (lf 15772262603) (lf 15772262603)) (node (lf 139654017663150) (lf 954875277631717452) (lf 139654017663150) (lf 139654017663150)) (node (lf 3359067) (lf 134149546344456) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543626759) (lf 10939072542) (lf 135253889826896) (lf 1543626759)) (node (lf 9002839869819446395028) (lf 116553870016540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1144008871808335916) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 1130494775464869902) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1171597) (lf 136347495456808) (lf 1171597) (lf 1171597)) (node (lf 1400987) (lf 4295295006) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 819754094670823476) (lf 1876163) (lf 1876163)) (node (lf 9445881521099734106334) (lf 1130512370469748792) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960965571011592206) (lf 98966986031156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 47834057990151) (lf 1135017065582231582) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117020816129425608) (lf 1144024264971190336) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162411) (lf 16846323828) (lf 3162411) (lf 3162411))) (node (node (lf 7315234853) (lf 1135017070347386952) (lf 7315234853) (lf 7315234853)) (node (lf 114912724033677) (lf 1135007169977434152) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395719213236274) (lf 1144030862041153620) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3309929) (lf 6789149498030877360148) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 5235040286) (lf 1153052362329145452) (lf 1122313)) (node (lf 135802102669463) (lf 963865983540641820) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696389844098957338) (lf 810743594733699118) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1693419988264583272) (lf 891797948303196180) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7748434236364146507923) (lf 918828892922937388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 1116987273641295902) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 9371846808334429126708) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 16845930564) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414891845003001860) (lf 100062001020963) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 1135023662652096542) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389501005) (lf 1117009263874179136) (lf 8389501005) (lf 8389501005)) (node (lf 3350935) (lf 140754334613612) (lf 3350935) (lf 3350935))) (node (node (lf 7449468967) (lf 138551552344142) (lf 7449468967) (lf 7449468967)) (node (lf 52232104501263) (lf 1144024264971190312) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727329300565) (lf 747682759421771784) (lf 68727329300565) (lf 68727329300565)) (node (lf 3187075) (lf 114360215797796) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 1153052357497307172) (lf 548869)) (node (lf 131403384938639) (lf 116561319559252) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 1117004865827602472) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320661) (lf 891797947497889800) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1188989886728839174) (lf 117653516083230) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 7010591510958326464662) (lf 98960341893148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 7822239238048180518958) (lf 1810587) (lf 1810587)) (node (lf 141303956300021) (lf 1071941933398343700) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 46731190509573) (lf 954857689941966892) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362592287) (lf 900815587817930782) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 1116991671688085556) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 1071964473856475204) (lf 3482023) (lf 3482023))) (node (node (lf 810742502000967812) (lf 1135007169977434147) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259970569) (lf 136347495694366) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 1135024762163740736) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522881) (lf 140754334629998) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 117660831105059) (lf 129754720993336) (lf 7158066364012550996100)) (node (lf 1466419) (lf 1135043456478969976) (lf 1466419) (lf 1466419)) (node (lf 7718215763) (lf 1144052852273938472) (lf 7718215763) (lf 7718215763)) (node (lf 9298276040563618382004) (lf 698136016963354636) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 42333143932939) (lf 107214061027368) (lf 42333143932939) (lf 42333143932939)) (node (lf 66524816023593) (lf 116553870213148) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510338135) (lf 9150485876150976970798) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 11007123492) (lf 1040507) (lf 1040507))) (node (node (lf 47832447049751) (lf 900827139535339566) (lf 47832447049751) (lf 47832447049751)) (node (lf 1614019) (lf 98962489376798) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1135007169977516086) (lf 7449927751) (lf 7449927751)) (node (lf 3195157) (lf 1130534361642156102) (lf 3195157) (lf 3195157))) (node (node (lf 8486322024707295297670) (lf 117653516058659) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 1135001672419213352) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927759) (lf 1144024264971239496) (lf 7449927759) (lf 7449927759)) (node (lf 3359055) (lf 8781478916191355863048) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074117765) (lf 109964249595932) (lf 1153035867104346182) (lf 11074117765)) (node (lf 64324987297813) (lf 136347495153692) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 9150404810258172526636) (lf 134704470204565) (lf 134704470204565)) (node (lf 113039213253971786519593014) (lf 1062934733606715404) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 43433863536651) (lf 112163272884264) (lf 43433863536651) (lf 43433863536651)) (node (lf 1548467) (lf 139646433083420) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 9150548926545760272430) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 1044926383417786406) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269787) (lf 98960543318068) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 116553870213150) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274569) (lf 1135007169977778230) (lf 7047274569) (lf 7047274569)) (node (lf 3522847) (lf 15570526312) (lf 3522847) (lf 3522847))) (node (node (lf 90068884478223274941366282) (lf 139646432993344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710789) (lf 918833285130780712) (lf 59928551710789) (lf 59928551710789)) (node (lf 909421) (lf 116554675683406) (lf 909421) (lf 909421)) (node (lf 3375457) (lf 7674584201973245181964) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4765048839) (lf 98959536447518) (lf 1153051260938453072) (lf 4765048839)) (node (lf 31339772698647) (lf 783720896249823260) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 918828888426643500) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 936833944174329870) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1155209) (lf 139651063988264) (lf 1155209) (lf 1155209)) (node (lf 4362575925) (lf 6442778654) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 954862082686713908) (lf 1892515) (lf 1892515)) (node (lf 141304359002361) (lf 1130531062167699512) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 303139) (lf 1144013269854871604) (lf 303139) (lf 303139)) (node (lf 127007083520135) (lf 1117004865827602462) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315742763) (lf 1117004865827602496) (lf 7315742763) (lf 7315742763)) (node (lf 3195187) (lf 1130533264412213352) (lf 3195187) (lf 3195187))) (node (node (lf 130304812884133) (lf 963882483530252364) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 116553870213160) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224480056519836713138) (lf 9372081014206750490710) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3457393) (lf 6789140491931134230550) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 127554489745446) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 1144030862041055299) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436465229) (lf 136347495546920) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028069) (lf 1130517864806744072) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1122437) (lf 136347495456798) (lf 1122437) (lf 1122437)) (node (lf 9076653869361651826838) (lf 1116991671687872540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 900815587818078254) (lf 1826971) (lf 1826971)) (node (lf 136905775456441) (lf 936833944711200790) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295408787) (lf 1116987273641295907) (lf 14295408787) (lf 14295408787)) (node (lf 4228243487) (lf 963865983540641822) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1116991671688233012) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 140750642962500) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113556504708) (lf 109955995140131) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532530700077023240) (lf 1144050653250650142) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 130307497500845) (lf 139646433230912) (lf 130307497500845) (lf 130307497500845)) (node (lf 3227973) (lf 81372987424776) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 10939072540) (lf 1153052358839484472) (lf 2483101701)) (node (lf 12282405043) (lf 1144052856904466556) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 7527055302971760164908) (lf 14295916691) (lf 14295916691)) (node (lf 69827109511283) (lf 738675560435449868) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 9887652997285959254020) (lf 107214463729704) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 136901614297269) (lf 138546787123228) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376054863) (lf 7896125293534955274286) (lf 6376054863) (lf 6376054863)) (node (lf 2089211) (lf 1071946881670430756) (lf 2089211) (lf 2089211))) (node (node (lf 14429642899) (lf 107214061289518) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 100059853537310) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 900819987475267638) (lf 6912794663) (lf 6912794663)) (node (lf 3293463) (lf 140754334302278) (lf 3293463) (lf 3293463))) (node (node (lf 2751782921) (lf 10939531328) (lf 2751782921) (lf 2751782921)) (node (lf 1044949476249731208) (lf 900815587817930792) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438291535) (lf 1117002666804510792) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375445) (lf 114358336749576) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 117660831105052) (lf 134153707094086) (lf 13221798021)) (node (lf 99517816152213) (lf 95660598951964) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 918828887084367916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204444672231) (lf 1130537656284774412) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 43433863667727) (lf 117660831105064) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564851) (lf 138546787385372) (lf 1564851) (lf 1564851)) (node (lf 843811) (lf 9298276001523035996206) (lf 843811) (lf 843811)) (node (lf 2089087) (lf 1130534359494672422) (lf 2089087) (lf 2089087))) (node (node (lf 1269899) (lf 918833290969448500) (lf 1269899) (lf 1269899)) (node (lf 8412670170696942895236) (lf 138546787123230) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 918844280247222336) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260709) (lf 15838699628) (lf 3260709) (lf 3260709))) (node (node (lf 11745452171) (lf 109964249645128) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 1116991671687872552) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315726417) (lf 138546787385422) (lf 7315726417) (lf 7315726417)) (node (lf 3490145) (lf 1153012773601722382) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134610055) (lf 100066497314846) (lf 134156257230956) (lf 10134610055)) (node (lf 93694038668630720082395158) (lf 94564442800156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 963864884700430380) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957162926262) (lf 1071941932995690510) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 114358739894408) (lf 810742494416699427) (lf 114358739894408) (lf 114358739894408)) (node (lf 4094074925) (lf 783720896249823262) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 1135006070465888308) (lf 1990851) (lf 1990851)) (node (lf 17249059064) (lf 140749837656120) (lf 17249059064) (lf 17249059064))) (node (node (lf 1351843) (lf 900819985864613942) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 117653516173342) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943819) (lf 117653516173376) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 1108013062084804712) (lf 3359031) (lf 3359031))) (node (node (lf 1062952877763674276) (lf 1135019269370642508) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 138546787123240) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329415253) (lf 85221547401228) (lf 68727329415253) (lf 68727329415253)) (node (lf 3211639) (lf 6789149506826970382372) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1153052357631524902) (lf 1335429)) (node (lf 4362461225) (lf 1117010368419266646) (lf 4362461225) (lf 4362461225)) (node (lf 53331750395977) (lf 1144030862041055272) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641205941) (lf 16845438984) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2885787659) (lf 138551552344094) (lf 2885787659) (lf 2885787659)) (node (lf 31339772813353) (lf 100060793061404) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056395) (lf 963865983540789294) (lf 2056395) (lf 2056395)) (node (lf 141303956185273) (lf 1107970730551590934) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117110136283269) (lf 1135014320024813612) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114325175) (lf 1144009971319816222) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 9372080995515052818484) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 13288824902) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 112163272884288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 819749693805658152) (lf 110514274869385) (lf 110514274869385)) (node (lf 1067481769849749676) (lf 918844280381472840) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3227975) (lf 90169080578056) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 95660598911004) (lf 9002947964452679057476) (lf 4630618117)) (node (lf 16308953267) (lf 98959536406556) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 783720899605282860) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440279127) (lf 1130504670935449612) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 11610988677) (lf 4295295011) (lf 11610988677) (lf 11610988677)) (node (lf 516157) (lf 109957605818396) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 954858784151945262) (lf 6375989279) (lf 6375989279)) (node (lf 14020088513050675347516) (lf 828753601303609382) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782145159) (lf 1116988373152940067) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926090784102505085681668) (lf 954863182198259742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 9150503894947532996662) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 1130531063778312272) (lf 3473693) (lf 3473693))) (node (node (lf 2751766537) (lf 136347495456832) (lf 2751766537) (lf 2751766537)) (node (lf 5167996939) (lf 963865983540641832) (lf 5167996939) (lf 5167996939)) (node (lf 139654017663206) (lf 1117004865827618892) (lf 139654017663206) (lf 139654017663206)) (node (lf 3359063) (lf 127552476479496) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543577607) (lf 138551552344092) (lf 129756331606096) (lf 1543577607)) (node (lf 6936804533563976614036) (lf 109955994943516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 94564442964012) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775440055) (lf 698140415144149006) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11745222791) (lf 13087014952) (lf 11745222791) (lf 11745222791)) (node (lf 1466539) (lf 95660598951966) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 7379517383576880857140) (lf 1892581) (lf 1892581)) (node (lf 115457101795695841518534718) (lf 140754334040102) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1279055281468424204) (lf 963869287243235380) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 56630151028807) (lf 954873077803057182) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117020816129425608) (lf 109957605818432) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227943) (lf 16846274670) (lf 3227943) (lf 3227943))) (node (node (lf 3020251149) (lf 1117002671837872200) (lf 3020251149) (lf 3020251149)) (node (lf 12249124497688531386380) (lf 900819985864507432) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1657385143260479568) (lf 9150548947436481200212) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3195235) (lf 129751902421006) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355901063) (lf 13086752798) (lf 1153051262549065832) (lf 13355901063)) (node (lf 105015777091751) (lf 918829986595848220) (lf 105015777091751) (lf 105015777091751)) (node (lf 778323) (lf 9298276000423524368428) (lf 778323) (lf 778323)) (node (lf 66528440393785) (lf 747682760227078164) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161191059) (lf 94568939257900) (lf 14161191059) (lf 14161191059)) (node (lf 8389107757) (lf 954857684640038942) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 900818887963639860) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 1130517868833275972) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 954863182198366262) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 139646433083422) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742797) (lf 139646433083456) (lf 7315742797) (lf 7315742797)) (node (lf 3277113) (lf 1071986464089030764) (lf 3277113) (lf 3277113))) (node (node (lf 1433647) (lf 13087014990) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 963880277192015912) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306045013) (lf 1130480481410842632) (lf 66528306045013) (lf 66528306045013)) (node (lf 3424633) (lf 9002839860469435924516) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 107214463729699) (lf 1153030368606601272) (lf 1204363)) (node (lf 368681) (lf 1144031966183538774) (lf 368681) (lf 368681)) (node (lf 14027432137) (lf 138546787385384) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 1130533257969762312) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9597722763) (lf 94568939094056) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136297) (lf 1144014369366392860) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353237) (lf 1144009971319963694) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933496) (lf 1130504672546062372) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 47830836371475) (lf 95668450885678) (lf 47830836371475) (lf 47830836371475)) (node (lf 565315) (lf 918833285130780702) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 954863182198341686) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 1130531063107223622) (lf 3162383) (lf 3162383))) (node (node (lf 819750800901554310) (lf 13086867520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 94563234840616) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735147) (lf 963880277192065096) (lf 8523735147) (lf 8523735147)) (node (lf 3293515) (lf 8560036922513145774088) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000343173) (lf 107214597963804) (lf 135253084520516) (lf 10000343173)) (node (lf 64324987412501) (lf 112155286552604) (lf 64324987412501) (lf 64324987412501)) (node (lf 1531287650685304900) (lf 810742495222071340) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 69826975260727) (lf 936833944040112140) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 918828891447050372) (lf 109964249595944) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516123) (lf 1135019264605519900) (lf 516123) (lf 516123)) (node (lf 193520556818512) (lf 1135002771931119662) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304224719069) (lf 1130512369261789222) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220745) (lf 819754091852234787) (lf 1220745) (lf 1220745)) (node (lf 117111747322053) (lf 1144014369366392862) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 1135007169977630774) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 1098992668690514000) (lf 3408159) (lf 3408159))) (node (node (lf 7046766601) (lf 138546787147840) (lf 7046766601) (lf 7046766601)) (node (lf 13758980235) (lf 1144009971319816232) (lf 13758980235) (lf 13758980235)) (node (lf 139654017630382) (lf 963882476886474828) (lf 139654017630382) (lf 139654017630382)) (node (lf 3391835) (lf 135249057988616) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617368583) (lf 13086556190) (lf 17181573200) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 6442778652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672326) (lf 7527172396562072010796) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135805995245751) (lf 828747553117241358) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14026924173) (lf 138549404860456) (lf 14026924173) (lf 14026924173)) (node (lf 2056363) (lf 112155286634526) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 9297978767246163886132) (lf 1876131) (lf 1876131)) (node (lf 9445881521099734106302) (lf 936849887965347896) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960982613777399830) (lf 1116991674574110772) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 98531217785703672605851654) (lf 1144024264971190302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093896) (lf 112155421147200) (lf 136355080093896) (lf 136355080093896)) (node (lf 3244331) (lf 16510050422) (lf 3244331) (lf 3244331))) (node (node (lf 7315234829) (lf 1144024269602144328) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323533) (lf 1144014369366392872) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 9372081013107238862932) (lf 16577896691) (lf 16577896691)) (node (lf 3359083) (lf 108861583835156) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1188972292462395396) (lf 13086867486) (lf 1153055660998295662) (lf 1188972292462395396)) (node (lf 100617327796375) (lf 95663954444316) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 810743596881182766) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164280) (lf 936833944576983060) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 918841537910636588) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 1135001672419213342) (lf 16980091053) (lf 16980091053)) (node (lf 7852630117) (lf 918833286473154612) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 1044942876092203076) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044026257412) (lf 100066497658934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453641) (lf 1144030862041055262) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389500973) (lf 1135023662652096576) (lf 8389500973) (lf 8389500973)) (node (lf 3375425) (lf 1099009161364930670) (lf 3375425) (lf 3375425))) (node (node (lf 7449468943) (lf 139651063988302) (lf 7449468943) (lf 7449468943)) (node (lf 61028197523471) (lf 112155421147176) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329169461) (lf 1130494775062216712) (lf 68727329169461) (lf 68727329169461)) (node (lf 3219847) (lf 129753378816036) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3473789) (lf 8560118003799113007142) (lf 90119)) (node (lf 855780147877691534) (lf 1117009266760155220) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 1135019264605519912) (lf 1712209) (lf 1712209)) (node (lf 136905641320629) (lf 1130512367248523272) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1188989886728839172) (lf 117660831105054) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 9076653869361651925158) (lf 98961281417244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 7896026214343152943150) (lf 1827027) (lf 1827027)) (node (lf 136905775554793) (lf 738675561106538518) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46732801187861) (lf 963877534184423468) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523358271) (lf 918829986595848222) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 1135006070466002996) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 1130534361507938372) (lf 3514795) (lf 3514795))) (node (node (lf 1026919682631049378) (lf 1135007172595253302) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874249) (lf 138546787385374) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 1144031961552699456) (lf 130307900154029) (lf 130307900154029)) (node (lf 3547567) (lf 1108019659154571380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 139651063988259) (lf 17181376568) (lf 1089541)) (node (lf 3691421747) (lf 1144050653250650179) (lf 3691421747) (lf 3691421747)) (node (lf 102158438002440724053245970) (lf 6715398563727063498796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298262528114529304756) (lf 1130481581190922252) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 24740957888517) (lf 98959536488483) (lf 24740957888517) (lf 24740957888517)) (node (lf 11511308765289750364200) (lf 117653516058652) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510338127) (lf 9298059828740921819182) (lf 6510338127) (lf 6510338127)) (node (lf 1007731) (lf 1044925283906158628) (lf 1007731) (lf 1007731))) (node (node (lf 10256632915856606773254) (lf 918829992434565166) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1630403) (lf 1116991671687872542) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 1144014369366474806) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 1098987171132375110) (lf 3277077) (lf 3277077))) (node (node (lf 2751782949) (lf 117653516083264) (lf 2751782949) (lf 2751782949)) (node (lf 8560226109437932765320) (lf 810743593928343592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8523735119) (lf 9298113886230101524552) (lf 8523735119) (lf 8523735119)) (node (lf 3457359) (lf 1153022668803866632) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221601413) (lf 112163272884252) (lf 127556637229126) (lf 13221601413)) (node (lf 93091568025198314593337380) (lf 138546786844700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 9297978762848117375020) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672243) (lf 1071941932861472780) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 25840603750407) (lf 13086867496) (lf 25840603750407) (lf 25840603750407)) (node (lf 1548459) (lf 116554675683356) (lf 1548459) (lf 1548459)) (node (lf 827459) (lf 1116988373153349678) (lf 827459) (lf 827459)) (node (lf 9445872513900345000124) (lf 1130531060959739942) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 237595) (lf 107214463828020) (lf 237595) (lf 237595)) (node (lf 117111747289221) (lf 117653516058654) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032777) (lf 1144014369366736950) (lf 8121032777) (lf 8121032777)) (node (lf 3178789) (lf 15570264168) (lf 3178789) (lf 3178789))) (node (node (lf 11745468587) (lf 139651063988288) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710733) (lf 98961281417256) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449944145) (lf 1135023662652096590) (lf 7449944145) (lf 7449944145)) (node (lf 3408225) (lf 8707601870102859120652) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597689991) (lf 98966985670686) (lf 1153052360450097232) (lf 9597689991)) (node (lf 65424767508503) (lf 810742494416699420) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 954857684640317484) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957968363734) (lf 10403037198) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14026907785) (lf 783720896249823267) (lf 14026907785) (lf 14026907785)) (node (lf 4362575917) (lf 136347495235614) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 963869282075672628) (lf 1990891) (lf 1990891)) (node (lf 141304291885304) (lf 1130533261190987832) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 319523) (lf 100059853537315) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 1135019264605519902) (lf 127008023044231) (lf 127008023044231)) (node (lf 109412288176133265261412394) (lf 1135019264605519936) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391797) (lf 1071984265065775208) (lf 3391797) (lf 3391797))) (node (node (lf 130303739076749) (lf 112161125564492) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 117653516058664) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 1135043453861691488) (lf 2007157) (lf 2007157)) (node (lf 3482023) (lf 90170020102166) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 135251071254566) (lf 1106053)) (node (lf 1071961176664227982) (lf 1144030866671910996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 138546787237928) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104933028053) (lf 9127026696) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13490004101) (lf 136352529055774) (lf 13490004101) (lf 13490004101)) (node (lf 9076653868811560468630) (lf 1144013269854748700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 918829986595995694) (lf 1728715) (lf 1728715)) (node (lf 141303956283625) (lf 10403102742) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147925125) (lf 1116987276527599660) (lf 12147925125) (lf 12147925125)) (node (lf 8523341871) (lf 95663954444318) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 1135006070466150452) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 140754334285892) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 109955995164736) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077006856) (lf 1144052852273938462) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139104127393965) (lf 1135043453861691456) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293509) (lf 6789077433839769534472) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 13086556188) (lf 1153055657374416952) (lf 4630585349)) (node (lf 12148170899) (lf 2684600348) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 783720898397323308) (lf 16309215443) (lf 16309215443)) (node (lf 66528440377399) (lf 747682759690207244) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 9887797121270128132100) (lf 100059182333987) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16711622839) (lf 139646432968732) (lf 16711622839) (lf 16711622839)) (node (lf 8523604055) (lf 918829987938271278) (lf 8523604055) (lf 8523604055)) (node (lf 2056435) (lf 1098968479434702884) (lf 2056435) (lf 2056435))) (node (node (lf 12282159239) (lf 954870335063883822) (lf 12282159239) (lf 12282159239)) (node (lf 46734412161093) (lf 900819985864507422) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 9150485880549023481910) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 13959913552) (lf 3375389) (lf 3375389))) (node (node (lf 7046766631) (lf 6442999872) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 918829986595848232) (lf 1663051) (lf 1663051)) (node (lf 69826438094895) (lf 1135017065582428232) (lf 69826438094895) (lf 69826438094895)) (node (lf 3391829) (lf 8781587002582412951560) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7231862348606289805445) (lf 6442737692) (lf 17181491270) (lf 7231862348606289805445)) (node (lf 101716973625493) (lf 98959536488476) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 94563235004460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672215) (lf 140747891376140) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9961448981879698046982) (lf 6442778659) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564843) (lf 139646433230876) (lf 1564843) (lf 1564843)) (node (lf 942187) (lf 9372062977818008420398) (lf 942187) (lf 942187)) (node (lf 14093884496544902529118) (lf 1098969578946330662) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478020865789331144716) (lf 107214463942708) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412670172895966150788) (lf 139646432968734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751456828358694338600) (lf 109956397858880) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309861) (lf 16846258284) (lf 3309861) (lf 3309861))) (node (node (lf 15772016811) (lf 954873085252239432) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 1135006070465789992) (lf 59928551661581) (lf 59928551661581)) (node (lf 893033) (lf 139646433230926) (lf 893033) (lf 893033)) (node (lf 3514795) (lf 107761669537806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 100060054863902) (lf 17181802604) (lf 11208351879)) (node (lf 93696104730989123407855654) (lf 1135001672419213340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 9298122878036193493036) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372058511608756486326) (lf 1130534357884059662) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1543675923) (lf 810742501865848876) (lf 1543675923) (lf 1543675923)) (node (lf 4094074909) (lf 810742494416699422) (lf 4094074909) (lf 4094074909)) (node (lf 1990819) (lf 1144013269854847028) (lf 1990819) (lf 1990819)) (node (lf 17249042680) (lf 891820488761327684) (lf 17249042680) (lf 17249042680))) (node (node (lf 1368227) (lf 900827140072210486) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 6443089950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 6443089984) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 1130538761970434152) (lf 3424567) (lf 3424567))) (node (node (lf 1062944631225090188) (lf 1144026468625399884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806791) (lf 139646432968744) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329415221) (lf 90170356359204) (lf 68727329415221) (lf 68727329415221)) (node (lf 3252619) (lf 91270471270436) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1153055656166457382) (lf 1597573)) (node (lf 385065) (lf 1135024764781297750) (lf 385065) (lf 385065)) (node (lf 5436448841) (lf 117654187327528) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 1044920334828765192) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5033271307) (lf 139646432993310) (lf 5033271307) (lf 5033271307)) (node (lf 66524279136309) (lf 100062001020956) (lf 66524279136309) (lf 66524279136309)) (node (lf 1663131) (lf 95663954591790) (lf 1663131) (lf 1663131)) (node (lf 1153058410315284712) (lf 140747891458070) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 954862087049461892) (lf 1144008871808172067) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325167) (lf 819754091852234782) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 900819985864589366) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 13288562758) (lf 3178765) (lf 3178765))) (node (node (lf 100617059360903) (lf 5235015715) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 94562295316520) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930401964) (lf 9150503904843137646664) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3293511) (lf 1153011673687425032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 95668450738204) (lf 1153035866970128452) (lf 2483200005)) (node (lf 8929043885775664726162) (lf 100059182252060) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 9150368781461153497132) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440279095) (lf 882790748511567884) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 13758472325) (lf 10939269160) (lf 13758472325) (lf 13758472325)) (node (lf 499763) (lf 112155421147164) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 963865983540903982) (lf 8523603999) (lf 8523603999)) (node (lf 1711436586065756220) (lf 882796796832153638) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1237141) (lf 1116999921649516590) (lf 1237141) (lf 1237141)) (node (lf 97926681079912863791333380) (lf 100062001020958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 954863182198456374) (lf 16577847527) (lf 16577847527)) (node (lf 3490077) (lf 1062963871671484496) (lf 3490077) (lf 3490077))) (node (node (lf 7046766629) (lf 136352529055808) (lf 7046766629) (lf 7046766629)) (node (lf 5302214667) (lf 95663954444328) (lf 5302214667) (lf 5302214667)) (node (lf 1144045712696983726) (lf 1135019264605536332) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3424599) (lf 129751499767816) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617319431) (lf 139646432993308) (lf 130855843250256) (lf 2617319431)) (node (lf 9002857885867424759972) (lf 112155286634524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 1116987273641459756) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 738675560569667598) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 95667109314694) (lf 136347495235619) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466523) (lf 98959536488478) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 7527091336166825705524) (lf 1925349) (lf 1925349)) (node (lf 141304358953199) (lf 882806692436803640) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 34636696838159) (lf 963869282075697204) (lf 34636696838159) (lf 34636696838159)) (node (lf 56630687899719) (lf 109957605818398) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093924) (lf 1117002666804314176) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309863) (lf 16375832692) (lf 3309863) (lf 3309863))) (node (node (lf 59926403964941) (lf 1135017065582231587) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 918834384642424872) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 1117009263874277460) (lf 7986913395) (lf 7986913395)) (node (lf 3309923) (lf 1153052356020912142) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13356032135) (lf 109964249595934) (lf 1153052362060709992) (lf 13356032135)) (node (lf 101717107859607) (lf 95662746484764) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 9372062976718496792620) (lf 778315) (lf 778315)) (node (lf 66528440295481) (lf 828747553519894548) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161207443) (lf 107213926957100) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 963864884028997662) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 9150485879449511854132) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 13154607172) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 963870381587324982) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 116554675683358) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742765) (lf 963886874261880896) (lf 7315742765) (lf 7315742765)) (node (lf 3359035) (lf 1130534364192292972) (lf 3359035) (lf 3359035))) (node (node (lf 7449468971) (lf 136352529055822) (lf 7449468971) (lf 7449468971)) (node (lf 43435743043599) (lf 109957605818408) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306044981) (lf 738675560167014408) (lf 66528306044981) (lf 66528306044981)) (node (lf 3449251) (lf 1153022670682914852) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597579) (lf 98966985793588) (lf 114361557975096) (lf 1597579)) (node (lf 532525) (lf 136347495694371) (lf 532525) (lf 532525)) (node (lf 14027423944) (lf 139646433230888) (lf 14027423944) (lf 14027423944)) (node (lf 134705544077493) (lf 1071941932593037320) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7453250302387237781643) (lf 107213926793256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953542185) (lf 109955995140124) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353229) (lf 7527172397661583638574) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410315186360) (lf 882795697320525860) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 47832446984211) (lf 900815587817930787) (lf 47832446984211) (lf 47832446984211)) (node (lf 581699) (lf 98961281417246) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 963870381587300406) (lf 7986815079) (lf 7986815079)) (node (lf 3211535) (lf 1062958374113345606) (lf 3211535) (lf 3211535))) (node (node (lf 1035927981531652258) (lf 116553870213155) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595131529) (lf 954857684640038952) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960527) (lf 109957605867592) (lf 7449960527) (lf 7449960527)) (node (lf 3391821) (lf 1153012773199069192) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 10939269148) (lf 17181474884) (lf 11074084997)) (node (lf 31339638464533) (lf 5234737180) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531270608053633044) (lf 810742496161595436) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826975162455) (lf 10403020812) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1171471) (lf 112155286634531) (lf 1171471) (lf 1171471)) (node (lf 1007679) (lf 1144026463994478620) (lf 1007679) (lf 1007679)) (node (lf 23623114846) (lf 954858784957300782) (lf 23623114846) (lf 23623114846)) (node (lf 141304224653533) (lf 936839992360697894) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1515669) (lf 819754099167117364) (lf 1515669) (lf 1515669)) (node (lf 112713432342661) (lf 109955995140126) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 954863183003811894) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 1130537660848177232) (lf 3440927) (lf 3440927))) (node (node (lf 57728185999369) (lf 138551552344128) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 819754091852234792) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696983726) (lf 1117004865827766348) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3473755) (lf 17180983304) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4764852231) (lf 94560953065502) (lf 8781695128555888640080) (lf 4764852231)) (node (lf 9002857885867424645268) (lf 136347495235612) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12617996332616565440534) (lf 900814489917128748) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310323415) (lf 882790748645785614) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171593) (lf 138546787147816) (lf 1171593) (lf 1171593)) (node (lf 2056347) (lf 5234819102) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 900818886352961588) (lf 1925351) (lf 1925351)) (node (lf 9445881521099733975230) (lf 12349300792) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613777399822) (lf 1135006070465789987) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217821732469624815622) (lf 112155421147166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080077512) (lf 954875276826345536) (lf 136355080077512) (lf 136355080077512)) (node (lf 3211569) (lf 2097275) (lf 3211569) (lf 3211569))) (node (node (lf 59926403915789) (lf 112161125417036) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 109955995140136) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662515) (lf 1117010363385905238) (lf 16443662515) (lf 16443662515)) (node (lf 3285391) (lf 114359142055956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188989884648439812) (lf 116559171977246) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135801968418983) (lf 1116988373152940060) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 819750793988456494) (lf 1810643) (lf 1810643)) (node (lf 1693419988264583224) (lf 10403086356) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 29139004465171) (lf 94568939372588) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564735) (lf 1144008871808172062) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 9150503893848021368884) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 1130531062973005892) (lf 3326211) (lf 3326211))) (node (node (lf 99517413499013) (lf 107214598307894) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 117654187327518) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315497005) (lf 1144030862041055296) (lf 7315497005) (lf 7315497005)) (node (lf 3408193) (lf 1108016360619688046) (lf 3408193) (lf 3408193))) (node (node (lf 25841409253391) (lf 963886874261880899) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 954875276826345512) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434676557187077582389332) (lf 828747552714588168) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3375485) (lf 135250937036836) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p31722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e4889428382de0a0c87951c382de09e429f819ea30f05bc8c351c1887a46fe3e387af90061eba19cc31d067146f636b8666a2ff14448bf51bb8056020a8b8c16722e146e62919178a36f01c41b851878a7e461a8dac5690dae16d28d9c07721cd46c62b486bb0b21119689f807c88c71194231436d8a660c9c1b64467864e01d4233836ea35f126c225436d86e60db288bc4a9222d46b628685588e3b1fec38e4777901e1ddc160517982ce06b48bc51ab8bba199a8d4c1ad0105469e2848084a34b14941fe835ca347139c2dc50df82de437a228c65705151136226847f08a1468632b846e869b0c941a6519f86ba4676068919b8e421e528ccc5310aad465616a8206a2e70c9402391948f2f138c272802484d70c7c135916d032a45cc3cb5197864e14240238393232b0f841a5446388c612628c9c5350aad1d463a887fb0e1a00028c8c5b5231f191c27842818bbe0b8213fc27f05020b828c6c3930ab11f563fe87d509a5068e0b781a2a3171c3c03f515b8a660e4c8ad51898f1601fa043c01d017902162b48594800302140008086a30f09e40d151858ad216e28c1c52f0b7146062848556a2ff177435d8620a2fb1cc439e513b839e0b823c5d13b0f1506560b3852d032945ee29a8276a2f307e40c9517783ea035a8bac04b028545ce3e18756a2e307ec0c944718b26139c310446f88de121c23850f580ee43d28b7c42908d9145e2ee851709e142661929098a2c309ac8b04fc5805a00a47e2516d8a52116c1af516ba2ae016438ac7db01060a363e1871485170a2c166828ca2d3142c349855aa2c3059c8b0516783ea16ea8b2c7550e431fbc3905163a27e020a8b0c52300c206521b4c32706d11cae3ef872a84bf01c41b6425b84be0b1412d515f82921a9425483110da2422c0ae50df80ee437a321c4d30c861f543fe87eca2bb0e6c8adc50d0aa918a6241847d062a1b7a312c651221916660b680450309136631484d90c49165e2cc84d70b2d45662f985f91af9455e290854ea2ab146c0c651538bba188a8a8c5dd0a2e188a336c3130509077e82b90530b8241520bcc1650066077c0bc46698cd21384336514f84e2204c3b7c7f70edd09ee13d846aa29b10ac2f247eb8ffa1faa8a5c17103920092406c0591019452600c84f0a28f14b41aec31f06b9451611682e0a2870b2416d81eaa28305bc29d84f0a27f16f4386513d81021d263a4913b8ffa1c3a3b0c7ef0ec1203618f835d01021e463c887fb0e191eb6406880f0f591ec63fb87b0900314bc2ab417d82ca434c0be470190021c0489cc7c7097d1fd617483188e071c0c3fa4337863a0cda89bc7fb0f2144d6242849707c944ce0b281788d6b1a8c35a5131840e16e2897c31d09f20e0419b512d8c3a1b1a895c3b107a544a624d833d07c9449e35684b90cc61b7a892c149061a03340af51238c321824278458185ea160435c51218f9a1f3c3c1511f8d56127430786ca8f6f11843db873e8d93127c364511d8d561b1c36485dd0a2213c288dc16d007e1464128818a8def1c3c37ac00d0dee1bd288cc6ad0c8e1b7c24385e4a22f13043699115a1121f12889c3170dc54446287855884ef05bc13b81a2a21f13ec0bc510d862a1b72885c23505c1416e1168286a03f407c829867720b51dce88187728dc71ab437147758fbe1dd2884c32502da0134012510787264352392c7fd0e4939be7378e6d0931441628d804d06951e3e3e1878ea2071ff43a45101872e435629990fe813f053404f473ba1aa1cea1b5c32706d543fe193836ca1fb14e42a08208a1eb0c9c87a50f1a1e21cea87dc59b041943e620090978e0a1d02385c70b0e751e9e84b87a6a1ef1dac3ff50f58a820db2879c53f034543c640787c4a1df04340888024a1db071c10650eb893611223d2c4a708021c2c3d24371864e0dc2874d0d70981439e193854106e106960b78541034943963c6871b8fde1c6a3b5c80f0f491c9e3ef87268e131c243b550e38d561b22870c7fd0f15437e2a081a2a1bb1f143dac80f0f69436e39887c68e0b1c143d3470b8e1643663e284c0a1af424c3e350d5901e1ffa3dbc7030f6d434e3c787c30e9d434624f83eaa19f1da43fb87328dbb1ab436e50cd860e0c3c64646b78be60bc435b50cb8ed21fdc402455f838e08222aec55d09aa157a864c4e109ce16d2863c4d509ae16d2862c7071011430e05090c18ae242ca3f0c80d101e1f8285fc311165d42f608a834708a11f9638287e4a1470bcc85150bba1121ffa85cd093215942de35284b30b4e1b3a856c2ef2159084616a8210a16b05c40b982e0a167071c0f850b18d560bf42c786caa15f1a8c35b50ad8d4617cc35b50aba13a0c623adc77f0e63200c39846f38de61d6c0e2476790061d9a854c32906561262853c4230881092e125909ea14b03f42f3844aa14715f435c50a1845a427e0e382f905c1054e0a38152a13b424c3bf509b844e09c284cc517069916f63fd87508b7716ec26f85bc8f0b1c243c247d38de61f4c26950978fce205284ac4290895424e4018800a11b1a9484650918efa423e407873aa11b12d40a485a706221b4c0af908b902e1d0e3e78742a113203c4065087814207c2842c2f903d91cde25384ab16e11c1e3838736a107104c25384c0a103051c1748152a0ff0524255830502b936d620984191b69) (ReplayFast.packedGroup 6 0xa2a923c4b7248d4a0e2bd83b10d721dee3bd83d0a5030ec41e8527f8226112a3f0c7e10ba949f611390caa4f7063c13750cb85e2432c857473f8ede1cfa93cc06f041949de84486d2a4eb10b407d5273832e035410347b38e721eca938c5a70da549be31886d0a4db14540c5526b85ee15c435c5269885211aa933c5f90cfd49962f38258a4c70ec4201526180de009292fc7a30979497605c81f0a4b70c443689259a116057a92bc17503d54956050857103e116be2d786d2a197432c12452539022494684986b68f4f1b4c3d38402a49f0b540f6524d8be242ba925c5f12395492632086d0a48f0c2c922c6330da1490e29a819e8e6b1e8439a51c78a7a471a3bdc77b1011490628c8186a47f0f0424c523d900e1e841ea523b888e48e602587e8830b01240c25237823218ac14452358a1e061a919c507006548c601f8188a31b14348c64773a40609043b9522f8a1648a28f7c05300f945c68b891ee81eb03d4012522d8a5a064a915c02d227a486a8b8d1710e9d48a6297868f0aad484e03891c48a9f484c2a7512d887644b23ecc06f0fb1489e0498191244b033c08d86f48f871c342de87c2a34713848d152178a36485a911c1b50a0a091403e874902f548460249210a443010c08b51d78a3601348eb521f834242840d1427780e609da90ec0490a32094c0c5521b89f600ca1a7c51b009a0d3a90cc02900a6020290bc04d06994856041870f220600ca3e6c3910f99484e3ed9171851a0002751c04b1d451f3602387cc88f70ce419b842307aa1e8423d45278a4e45c2908c50f241f093c0c5520d8a4e1f02901c2412405482e285868f0aa94826146807ca40f0f0c902c507066d097e299825ea40714140bd52018a4a00a41f7880ca3ff044c12c456f877615ba8fec5330ab147ee11682888ee71dcc15351f9810244fc0c9425f872e097a8fbc541034147d61ae87918f2201fa8f9c6f123e31c5c05740338066076489951ef807208fc0bd51ed8a32062a8f5c22d06260a228f4c47d08d9479e26a90fea3cb0be485951e381720f9a8f0c1132129477e09680faa3bb143c0c451db8a0e44cc8698338a3b314d428791d7834606840c590a10311475628d818aa3a7146c0c451d1807e06127ffc06b21a90fb629181b103250f9e1f3848107d91f9e36b87e68fb308143ec4fe79ffe3f9a093c0ef024d473e30184f0a3931f1425f51bd897e1d743e3519d80be46940fe919ca37308b412a517f8a7e06828bcc235229945b60e784f0a2d7185c22350e589fe024c01a81dd015e439419b5165a18e2002897c52f23011d6618a82e08d1701743ac46698d1619a227bc4f70cf2153a3f7c0350fdd44b62818338a25707e40c9510f8eea0032851d0a301a11e660fc87989fff116c7ff50bd898a0cda851c7210df13fce24d8ff18892123c1f24fcb81261bd23eec7dd1fe53a8e22290989b5336a40928d2e901f14bc2ac48038a6215623fecea11d4612623fdc5090ab11fde02e81f90a46064a3f7c3cb225d1fa6289834a8eb3473429681f90eb11f9e86491bc8fbf0fc41f78fca8f3303448b281928eb31e643ac81928fbb06ec0d58ff08fb314ec0d047d78e4e00321b7c54106dd1f3e1bf916a8f9b0c948e447c380a646e23e0c05722f1145e192851684d7019413547bf863e45b23dec165221d160635185808f771aac89647ab881644aa3d4c49b217905660a4815882bf05240af417b82ca05ea0aac14702a9053e0a3814e82a3051c0a84335863a0cd219dc31d067505860a4816082bb05240ae415b8292056a0c8c16703210d7e18f835e8327059c0c946d58d4a1b52368c6a50da11b3e35286ce8f0f1a8c85146b78d461ada35cc6a30d711b4e35286d28d0b1a148bf47458f0e1d1239cc7870e711d963e787648f471f3c3e6477b8f9e1e8a37fc77b0dfd0ee63e183b88dfb1f0c37e472d8f861cb23d0c7e70f411e6e3f3879a8ed31fdc3b4475d90061d72160c80305811e7e401879e8acf203c2b34779901e1de23b6c80f0ed91bee3ef86fa838b1fbc0e2422b8ffa08aa38cc7fd0e311bc63fd86f08bb71fa42ed45678fba159a269c7d909a51e763eb84d288f71efc23d47798f7611ea3b2c7c108f51d763de847a884f1eac21346fb8f52109a1dcc79d07710b063bc82c084571d9411541c58eba0712006c6fb00191be637c800c8de31bc400646fd8dfa003237fc6ff001911c635d851108e14736296806507e20d728d2c05f23490656032819484bf0c9c12f515582da45528a6c6af229905e62808178a28f01948a346c98d561b22892c4b52249444629a911081f7052c07d45e58d5e17920e8c17103a11b6e35686da8dbf1ab436f46e18d5a1b820d0c16f0341067e0b7819e87830ca41e0418d82da06320c5c16d0315061e0b68186831305b40c4419d82de06721a7c325069d15be358856e8d8f1aac36346c58d561b12361c6ab0d850dbe193836e846f05cc11b418582da0612365c6ab0d95472e17b90ae86970c941a54349864a0d22141c0730505119e29e8466a2f701cc8bd5127862a449a0d2c077034944161929104a163127c8584fc980be01947e451c987b60d2a0f9c42908d107be0f782c703e50e561ca90fea38f01ac87f51c58a7243fa8b9c51322e5428618990a08eb31dec3ac46698dae19a2139c27305c146f629b91bca1e7)) (q (ReplayFast.packedGroup 6 0x2186307844a82fb05f419b4007800e3d2a3b0c261054e19c42ab474b80aa01f2003c861011a001a280c093015d001e70880071c7d05e602c814d01ae08147178033835a14b473540079d92218401380070066140402c874b0b9e39a497681f5040a3b140d6852d032639ac3a9837922063bf40bc804d1d4d1d2e02c80270b9e1d2c77e804d1d4e06d40bc92090e9d1d2e1bc8f008a0314042e78f1a8a0314e487f83730722140407185cf1cd1140678092e886df0dcc1c392131e3500ce00385d10b9e3cca003cec910c2009c1b78501036a00cc3a7828d1cea393c0da850100661d3c146874b0e36077401388ff06e601f40038053015e0f343b048ff836a1404019874f051a1d2c38d81dd242a486400380af079a23fc7328f110726484a73ac36f10c244040da850100661d3c14680271e2a393e02c807c98c73c541be8f2e8ec339949098f1086df0dbc0ee807b1d920b2416d81f10ec237ec631850b24523aca631c52f092e0b2424286cb174a17442bd8ffb17360fac20e91ac8ec30774764886105920b6c0f8849702961214249814d22120124287923507d61d8472781870d96113c75781ad1d6e39d476783cf0876318a757cb9b0af62e92727c1dd1d6a3b5c0d68e4e8ec3077416482d7052206e43b0436f83ba3b2443082c905b607c424b814b090a0b5c0a68f37052206e41b791090092143c91a83eb0ec309645cd9229079e3c321b7c52f034207d40d187d903720a440ee82c905ae395c1b78eb301261c449178eaf0ec2095c5d1822305422e4a7bac14d040a035a757c67103720774013826106de1c3c38987190eea02bc1e78e9f009639cc15382431d661a3c7574f379d9214bc16482db03e2052c0a687d903463a94884850f246a155c88882ad06e6397476b8f01879e4392764c5c51ea13aae25592c486df00040138497091a1214249837300fa016402a87fd1d0e04cc1b74e4f879e2e6a722c0d71cdd386e29a81a090c30b2416d81f1122a218416482db03e2052c168814d1c9e4b8447d8ec9041a08240b78025064a45dc1928e451d563c041e58f3701c24b940da8e1a9d934b840a5814d25c64b9c7ba81fb1d9205bc01284e303414b9e971814d01ae052c0a692ef02de009419292e6a5c34bc49708e449c9f218416482db03e2125c0a582d1090a05341f58325004a05bc10492ed25de4b8c9788e4f1c894bc60ec81dd1d554bbe97781fd03f23b2a977c497091a12142498e5903f639ba976c14d01ad4bae75b81f91cbd393e7178e251c5a07e40ed92e2922b052c0a6891490c3393c16482db03e2052c0a6886103b6077448a8e2ca2630b6c16891309cd7053406b81f523f124560c4816d09b60092430c2c905b607c448a8e4f1cd6121424b83eb10c223ec8bbc0e311fd23f6182831891f7052c0a688fb11fa009247fc8ff079a0f2471b48ff9c7a0f3c779486185b6052c168814d040e4b8c973802511fe21848bb88faa5cf240447e886322ef033472f83cf1c4939ae16482db03e224540a5814d064a44240128e6b113a3d8e78f839f1bf73d8c0d381b51bf53d8e74c81ad1bed3c7e78f81b7035e3a6278fcea7034e3b12735c2c905b607c40a6814b064a009426e8915092e12141a583e9029a052c192802509d6139416d82d10b72038c1034e4f85920b6c0f88915029605347228ec91c9e00940b68eab03b2069c44e4e4f85920b6c0f889151d9239140a68325064e3c0478f80350a5a01947358eab03b2141c0d391331c9e1d1a735c4db0311393e2de912b032645dc7354915892e052c242814d02de009419284db07d624547228e4f03123aaa727c3251e02136c29d81d911fa0f2c79b8e4f1ec64b940da85590742386a972c1d9113d393e0db889e922b121424b832507d64b9c0ed88fd25d64b942428497064a0fac0ed88fd25d6136c164857b122a393a975c1db09b60c941648485079e173c77e857b1e1a245648a92290d954b9e26d832525ce077447e83cf03123a7a974c5cf1df94b9e0c48e2ca5cb173c72052e38296053447588e900494b860ed8e2c8f77127417d87ba830f09440c352df8156055296ec32b064e11aa96dd0ab0d711dbe3b78780a5b305c40b78206822b045430b844ca5af12a435281470eb9094e2148448831b094c0c652d5839a0832969c60b0c3613c2968c4a9259f4914966d115097d4b2e1d683a50a660dc2922c30b24894b2686d84c0a58f123c244846ca58b057c961d0f1097d4b0625484ab169d1d963518764a57f150c34e418d8a32063295ec317041f193c25c86de8417083c167820aa57712e4327846ca573108c3bc47658eca1ae2955c66325554ade95b8cf70536335295bc2a1052634ba95ac62b0dbd499e1509266a53718c494d52b3862e1b82958c53f033d4abe21880faa55b16a495452ab82660a22954c311096e1b4a932c0fd24c943ee05f90faa54f01cc0ce52a58a2a061a951c6510dbd4a861138297048d49162549244a53f422493850cb8bfa432a94ec3b107a94a6e2118460a533065c336529789b241c2937c4af24dd4a5618386d0a4e312cc93852939016492a93ec5f324f94a4617885fd215d1fe625e87a30ff11eb6211863108821eb43685289816a4a22947c1c7062e0832946c4b5062249c2945c5a90da54a260588024a50f144c1a647658eca2022942c62b0232) (ReplayFast.packedGroup 6 0x15520c6d201063e43840e98029092e052c242814d22120f948d38f05066e13242818f7d031a463474252e5a1c207640e98497029612140a68ea122120f94777831d066e13242818f27031a39ec8c6ca5701464b928bbc1b90692381424b814b090a053402c8ea122120f9470bc3a517e12ac61a4851f1c0a0e9c558805900ae015475d8e8b22f63b640dc8000956300a403f49c99d5a3ba49088e84874f125c0a58485029a390470b8f331e3600a41be831f00b245dc8c681d91d4e05b488483e5074e3bf455889c91396028c01280491d06462c972d0e10dea040419a518d9c82385c7998f1b22ee01641be8029092e052c242814d231a3a9c0b6910907ca0e9c77e8ab118ba272c012804902fe3a0c678810700fe1e2c19a518da2ee01641be8029029a06d49008081242a3d9c38784c50e3214047348e6b01ae0814762517780b20df4014814b029a0f2c77e91091d4e06d490a84c5081a2032702c3490a3e45dc7998e050b963d9a702c3491c0a1f6407651779c0a0d24003918d22ed48e630185e4a31b142419385692282150424b848505ae124c86f918d225e192c1f285e50c061642906c16f0d2547f677b83831e5d45de1a48f2f0b963d42771c3e50b29387e2e58e1e9c0b381470846938a120b5c2498569225e13c4349868d0bc9381670281ad1d8138167028e3e9c97020489f85269c0b38141b68e4a88cb015c23285269c970d247028533000e1424193849705b60b2424282d70926392c1f28ee30ad216542c881eb02da13c489791078c06179434486c69dc700a4760805701021c342de85271ea1394e75f8eb71d320f2c0ec8c5c9c97441c702c3510692147c0a5814d1c82385c7998ec5005206b402b85cb1ece381477e91091d4e03b41b79215098a39aa702c057035a00a41e5838301021c3c38690e10b7a0cdc26287c1032645dc734486183723b8a1a4c51f1e8a384472580e305b63814168820d029a052c164834903d644242cb8497091a12142498e530a3a14d4299853125de4b8c37181ad10c22ef45d885a71cdd394e72580e305b63814168820d029a052c164834903d644242cb816d000e1424242849323fa06849779239004a05fc024844925c606b402b8a4d174e02045d9870d020e16f4742920d1ca54b8e7178ecb1d763e2c72c5239a5de229449681ad1d963aec1fe8e58a467448484151fd872e1562725c14d02960b2416d834903d64424003850906e647f433b4c2b84124bb22cbc029005e38da1a4ce0505b60b441a480e304190d262cb92ed1c0a001c1a48e11083a440472586771855392e10c8213189e2bc42d580cd1cd9165e0038509059212142ca859709be48e43638e4b235b1a542ab4e4ba472384472591ad25c1392e91c91ad1c9530ae615821f1919392e0039239029a052c284859509d213ac01280270692384491983731c963a92919c0070a12165426f85589c970e5c97180010e1e440c9018f092466392a91cc0e324714b8e9708e331db23b5c74d80590a0e4852970c1b503723a6a91cc0070a12165426f8e111c0a0b6c168820d247206b40dc81a10aae1a4c75a523985b63814168820d000e14242ca84df03424bbc8aecb91043e2eaa430c0530f821d5c14691010cee02021a4c509090a124c1ec839b24720d242ca859709be21848ae522f841a06828d6c2c905ae48d448a804904b13c5616482d70a6a155c91a89150346184402482ad04b1381600385691c0a3c542848085235a164a914c02d005238b2904c5b50dca4a8a47cc8f9043e26428d6c52f0592123416884850b6a10742aa86e50d8e1a1c36f50e5836a48ca78ac51f1e890636024818c9c0b147c7028f449c1314bc2da4e058a5e001c2b482c905b607ac24682d11c123c547c4852f000e15a42da852f000e0b2416d81eb0a2a15a43728e049e2b14bc28a85569c1314bc00382c905b607ac28a85570a5e001c2b482c905b607ac28a84850d121a1c3638e058b2210742ac46779dee0de478a451f800e0b6c0a582c9029a147c33b8e091c0a44240f58f369c0b0dcc8e28e051f8b0e1477b4e059c0a0ddc7014e099c2205340a5851f1c12442433b8373037a0e1c1bf8e3d1f8a3fec788921b24261d3c732828d23dd38267048385070e3bca704ce090702380a73ac5c91e0901f6387807c8a3f147c33bc5c91ea1153e2e48f228a3f001c70890e5235a48240a6814b22123bdc27c81bd0a863c5429c91c5236a39d47ae8edf0a3e19dc2a752098ad214540b6848d05a23c54193853909e20dc42da86590dbd46b6872814d0296442477b8e11235a439471f81bd00520164040870f21c20d440a6814b2212150c27c833707860ea420f50e5a1ca38fa8d8ce371e6f144c79b50e59c22439475251ad8ba63cba8bbc1f525d943960de922b0b92015c0298f511d823dd47334f8b81260ff48ce4f898dbe16d27c3c1b724353e0e19f80249ceb001c28a816d0ad2052c24282d70926053476483a9004a14e402484f1236a11242f286911ce93cde1ec80849da33cdc29d85371da13cde7bf853f1d953bb602c835e9dd73ba477591b51dd91a163428f7d1f0e46d47c446858a221a147bf91b11f151a1628885dd0d0a3e0c7698ecf8ad24502764c325064e0ea2757c51311fd39d635d82db059211c426c8e4f82fe07aa47fc3d906951e5e0a5814d0f2d))) (q (q (ReplayFast.packedGroup 6 0xcd60bc818705b60b4419a803f0f2e0e9a19ac179030e105c28f8497090a05bc3cc83e5000e0b6c16481eb0fbe0cd42a0808f21fd0cd624b848507ca0cd46308b9d0fde0f2c71681b71c811fbe77e81b71d3d0cd619a87ef0796023c62e837507023c6a3f7ceef07de3c123efc14b029a009426d84e90b29147e0e9878f0a3e0e523c7c03f12291d4e72081d91d4d147e28f8e410b8e391a28fc1d90b963ab220bc179030e0b6c1688535074f068406f820c872b38f40ec8ffa8693105c71b433f855e04cc32b8288830f0cfc0c3418d892e123424284931c7207643fe418785920b6c1a481eb030e05e400382d1040e1d4c0c692ef072a3c7c1cc81d9074e3e1c3a7878f0a3e1fbc975451f808208121d3ce6903f23b121ccce9903f2395a1cac569230506363a982d105b6081c1d382c9069207ac0bc818d09ca23a441b81d901563a844938395226906360c3875305a20b6c10383a705920d240f58179092e052c242814d0f320f941cc818d06e6009428f8f1f1722076474f83811d4d147e24b848d090a124c28f90d50fbd1e660a5814d064a01040124399830e1d4c16882db040e0e9c164834903d605e424b814b091a1214249814d07ca063401287991e3e23ec1cc87df8fbe3aea47dcf1f092e1234242849321aa394c3efc1a70ff91e660478bac8ea70b4416d8207074e0d240c381791c7238bc7128e2d034e07e43a947918dca1b1a3a9c3270296053428f88a30049147e24b848500820f940478bb1175a10245d743a78692061c16d82d1067e081c1d38e2f1c4a38b40d383f103f22ec21d3c2d105b60cfc1038497074e0b241a481eb030e05e424287530f220f9428f83cb0f321f7c0ec808f18b91f7e74c8fc91cae14b41f8809303f2467a3ccc14b029a009447d879913bd1e4616882db040e1d4c0a5814d00821e5c01284eb0f2216e4977479983b20fc472b479192423d8c4514753829605341ba851f00821e5c01284eb0b724bbc474892b03b21f7a28fce9f1cbe3adc0ec83f103f230ba264c2db05a230aa20bc1d91d3d0e9e27482c905b60d240f5800709b6125c24283251dc50d260c38179000e125c16d814b05a212140a6816d221200fc1f28797004a063419f820706920e9c8c292ee874f24a449683cb07e2397a1a4ce2f1c4a0fc40fc892c867f037c0bc418d864e05e471c8eef0796037c1938ebb05b60b441038e6103f224a20c3c179029605340c38f11064e06340b6803f0049063675f8e3d02f20b6c16482d103d63fec0ec81a701be081c73281f91721061e75f817902961214249814d030e06340d781a703563ccc7fd8edd02da442401f9211223600947798e7d1e7a113c21d892f03f2037c732418d9c7a05e40c68006840b052c0a6889d113e00920c6c52d00ca053406b8e65012644ac3cc875307fa440c79d85690b7214bc3cb8f33007e486c7fd418785b60b4406f820682f30d240bc8f2e80673bbc02c83ef07e23c1472f85690a5e16e410280331d6d05e60c3818d067e10340bc4335866a38e219fc14b029a48a4884859682f30634702833f1c720df41a483a70a4a391c0bc80ec874f01648fa433f8a3e0d2470283a7030e0f2c19f83c3000e14242e58f051e1a15a429785b50b221b94897433f831a00a41a481870786147c70283a7000e0b6c0a582c9029a44240f591a70b96105c7568f23036a016440684c5242906360c383c30a3e0d2470283a7000e0b6c0a582c9029a37cc1e58e03221207ac8d38e1e830f38441a48e0518c60d2428f8e05074e052c0a681871c7206340d681b51c5e39dc716433587de391a0c6c059029605340c68e2d2212165c71b80810e1e438419b85cb098a391c40683f102f238920c6c059000e142416d82c902ea00b40f580810e1e1c348709137240a38dc2e58e470ad2469c2c9833f1c5e47342968e6b1c49061e1a48187031a06d416482db02ea07ac0a5814d113a2e6c44f8b991f0644d20c6c0290692147c70283a7000e125c16d82c9091a1214249818d03d61ff402c833503721e4474d433580b200a4284920101023ab43868569234e44dc2c99135067e13220c6c3490a3e38141d38497029612140a6910907ca06340a6814b2212385c0a6814b221206b419a8eba831b00a402c8791092e0d24242814d029644241f281870a3e38141d38007031a06e424b8349090a0f947028e16831b01640a6814b221200a40c68ab11d6239148a3835d217a3ada722c48d05a20fbc1f88e450ad214bc89786950d1a3e22722c49705b612341688485092605341048e449d6305340a58e77a2120cd2558c05923110cd61d29110831b01640a6814b221200a476b818d035a3ad48c590e10e320cdc28084c51cba0d743ec83ef1dd106360a6814b22123b5c0b680811736295c462870f004a4384024817f066a39dc0838bc4830f00a41a480070a3e38141d38509092e052c242814d03a60764558870f0e1a438489b818d1d3644241f291a7029a052c88485cb1e0a2724774912d030e3df274dc497091a121424987fd1d360164264917b230e3a1c3df8eb0899301646fd84c8831b2ac438691370e1e07640e980290692001c28f8e05074e14240dc917725ca48040c68ead0ad2469c2c99135067e132674c91cd0a5a39ac72b433f864a14bc0a582c9090a0b5c249814d02de4504012833f220e) (ReplayFast.packedGroup 6 0x14847a58515001e006c0bc82d7092613e419b833922ae0f0c21986710d0a3bac0c582510fce17947678f7e8fcf006400d82c9090a37543f38569223a1642342ced102f23d2c27b86848faf1f5c0148e3e8faf399c1bf800700a205e4040870d0b7a05e43fb8ec08f2b13e419b43fb800e01440bc8e411cd200a43a980810e1a16f41fd8e9100e63b1429687c087f739a47208007031a061c03d811907f601e23c7c5690dae16da1fdcf4b001e1d4c7c58f670a76014428a801900360fec0e9818887f73d2c2b48093005205e4164848501021c3c3868719226e02bc3df83c31eda08063498590831b061c003805102f23d2c16d82d1228648a43ab80810e1e1c348819137031a0c7c10081f5040e065c106807307f63a9c7208e691d22059490a81d901261bd42628ad3023a0d7a1fdc31f000e01440bc922901021c3438e9137228614841af83fb1cae38b47438093019e047409288af0de10fee003805109f605e42908f4b028a48ac2e98ded1c4a0fec8d88e3c831b3c6c0c687bd1d411d5e8a187531e360e1c1c28f111dde3cdc2a7475386fe3d12388ce57234a3ab21b3c3fd101908068a1817922ba450c10c8213172d061e003807b00e203b4003807706ce0b4403882db040e014400781791e960e541a481871d8a3a6471782011d6d0d261c88eae830f001c02881871ece3ab47238f0504030e149154187a452450c00380510a4e1d5c1468081030e08045c88349070a1d4a29ecec50b923b2a28fc3910e41061e73483851cbd059e7328e8d1c7a3afc0c380290126059a0c3c0812432061a1b3c007001e3d2c28a818903160b4403882db00ee081c03a807b02f2123416b851f0e224bbc56a8a4d01da12d43c787d7177616143ca83670a7a2ed414786e3175223a45de47d7880e05e452682f7176e1e6687486b88f2b05e420383510032006c7a5848505ae124c27885910c16179420f8bb70c5613041b183910f8a2ed422387b51766108c22e478f8b1e2eec5db82f72106435c35c472187b24412388c2d1000e01c416d8077040e0e547a5451f9e96001c168807105b601dc10381790a3e0e54977451f85a2001c03882db00ee081c5d841799e9605e439087d70f1e32dc003807702f21c843c78515196e001c007818903a6147c0c58251049e1f5c037807300a2006c16d848d05a2124c0de8f1b1d0639047488e6900561e543888dd5041a3d9c2398f6d03fa2e723cac0931e361454164848505ae124c1fe83f11ece3ccc2b4853b228217948da86c70b220f0c1ec80af0cee1c648c5478f837a06d475347218f1e3842388c56902f20b5c24987d70a76147c13b81bd036a3c6c7348e911d4e0c7c02c8515196e001c720801b001e00a4049914103160624127825103a63a0c2f280ef238607d4068871f0e421c6437a87950e221404266892f00fe0f0c77e83732209147e0de886082f314246fb816d196e001c00d851f0a6205e42b49191225d05e63c78e1102f21e640dc8ee88f331e3c6fb8cb71c2205e4003879900ee380c6fd806f1be60ff447d4e0383723b626fdc373222137ce0dc8e5c91f714943c78df7196e38440bc88fb0052001c02891f491f706e471941798a3e14240bc451f8a3e1e3c6fb8cb71c22001c039813b0f31147e28f82d1091a14bc3718df30dda1e3c708851f0a6a23ea6f9c78f1c2214d43cc869511f5147e6fb8cb7000e003c284818b0f1e38446fd8df30a3e155c15688fb1bff0b6c168806f041a067a6fdc5091bee32dc003800f0316006c3c78e1102da0b6c16882d709260a248c0879900de067c106856909e2181c2f24799835a1e6265bc045196d37de3c78dfb0a6a380c6fb81b31bfe37cc7114e038f1e37ec0da92e10a6a3acc6f9c5092359375616d82d1238649e48c34cb78a2a079c0c4478f82823b7c65b8069000e06cc3c78ea4996f06ac7604c5d81ca0224003478f83ce1e3a615c14b029a13a42758024973b116c65b4ab1883632824efc5370b710fee02c802f01022034387870d07f60fdc870913708f63bb20c8c1ad03f209948f7913f032124be1bc835c925b052c0a6816f00ee0092495c507007644f4899492988b627ca0b3c70d03f2059c38e85bd0326064406784cb02361bc2493c4b702bd0dbe1be836e922b3cec2938ebe91ff0bdc35c48fb835a3b4a474c1250c823a5245ed125106f424418c47ef87de0fcc1f88f228fbf01dc8fb43ef892e123424284931cca39bc1f78e608faf06b40de8ec48f3306e475a479786fa4802349d1b52239147e00c801b0a5e1a4a20bc7d702110e5629c9184866b0f640f842058c9e11a20c3c02b027e38a20bcc68d2331023e2898041073a23fa003c00701d605e2003c179000e125c242818702de1e641f283350a76147c0478f33082e068a047c179030e05bc3cc851f1de60cd429d8007029612342428493029a068c0478515007e062c01283271e220ddc10281bb1dba461c13b911b049e0ab47a08e8d08e63cf473e844f08b619cc21d8dd4840b024445e408f8a3e061c19a817902de1e6477980070ad2125c24283e505b60b2424981eb072a3fec0db8205173600f40478b99065e16545cf8511089d147e2e98007030e125c242817902de1e641f283350a76068c7a284178a7615a424682d10a1244bc9048590874f17247234335882e0cd479d85c91e65)) (q (ReplayFast.packedGroup 6 0x20347a883fd1ccd0db602c80810e1a16f4003806f1ea2149c760436786a24b8c977922c8693006400d85090ad214bc27885550b6a123416882d70926191c36f920b0bc90ce619b90d32265064e1cd8eae804f0f0c28b4001801e021416d82d1000214d40138193245d0a36387870d220644dc1ae84c50a4a44cc7564193801e011e06d8006804f02140008535001e001c00b8f4b0a1215a414691408003064c000800f000e005400b8f4b010a14240bc8339001e001c0238eb71d760de40138ecb099214941b38e58832700040078007008e02140bc8f4b031e015c33b834909924bbc1b6870d0b7a149c0c9852d1e450db601380828693003c0038015002e142419cc5690a5e13c4146c28d0ad2005400b826b859212142da81878d260ce2000c00f000e02147a5800104d6015c29980450086011c0138015001e005c7a5850902f247f40c383491ce60204495870f0e1a074c87085bd240a149c1e191a71d090d2602391fd00ae011401381791e9646ec387870d21c216f42938349066e3a947a883c31256074c8d34349808a05e47a584c50a0e064c75681f5002a005c28482c9090a15a427885b707f60a362c880bb0b25061e8fe805702f23d2c73c8e9f23761194911870d1e0a3c242de856909e21774785852b0f8239ac72f4001810a003c8808085001e001c02281871d82011c0bc8001051a3bdc7528edf0a0e45c2146c493001e14cc00b8f4b091a0a32000c18700010a368bd920d1baa11b48734001801e001c02280431ce6011c73c85071cfa009c04281791e96000438790e12206481489983c303a6469c00780070086172c742426b8a660e5c3fd4187801e0db4042cf4b030e02141b991731f8a3d120c6c16d008a0092042c0851e8905161f8880c810b061c7a5814d028a174c0428027005e00b41b7826b017a0d241d340858ba605140c38f4b0732063414684fb031a3d2c1b7832702f224b47ba80470086011472f8e791d3e014c040870f2446440c0428f08851b061c0a28399064e0a3449680471ce90d2628987cc831b3d2c0bc800f00a201dc038818d0692020475b87c31cbd0e662e98145030e05e47a582db05a2053427b847b001e01440388207031a0f741ca80bd03a6079c040892b07320fb20c6c18d1d7d11ee27b85d3028a061c7a5847b09f7148475f805709f5148616d82d1072a037410344fb8a4613ea0c6c18d1cc913ee0bc8f4b05b60b441ca8e6b040d11ee27b828d8ba6061c0bc847b25de0a34029808107db1c342de83ed0a7913de0c38145064e24b40218e7f02f20514193892d030e01142e98f4b00021c3c870910309ee44b427d81791e963a947ab80858f7a14440e9808489f70b6c168847b041a1f7a23dc0bf051b172424b848d090a124c73780dd1e7509ae65b8e9e828b061c1358145004e00bc01685d31e9605341b780bd03ce3a920a2c5d3028a05e47a5828d00b2020438790e108f613de1e1879506dd11ee0bc805901021c3c8818f4b029a02f40e981e70f7a3a92146c1791e96053478883dd01ba02f473081d303ce014c75080810e921ef20b2c05301b639820a2cf4b0ad202d405b80450086011c0508179028a1c3c000414582f23d2c88181451cf23a7c27d817b0b2a09142888f08828b43847a581451cf644b479385110b29051627c831d02f2051402c852101022034386913706be11ec35386a91bde05943e9426b830e0a342a780a102f23d2c0a2814d00b2148440680810e1e1c348709103226e0d7c2e48df109ee11ec782826b07c21ef428bc1d3017911ee25684f90ba611ec19b44f79be212b40508145008e01147828ead09f248142e9847b876211ea1d3c1e71ff50dbe1ee83e11de50a367a58027005e00b42e4826b829a3c141358eac84f3053472f8e5704d70f84100c1e7017906363e18080830f001c0c6806f040214f40bc8007031a01bc1008f4b030e09ac13c828d00520e9a146c00700a205e4040870d0b7a0fb40fd8f5084f3001c0288e411d8a3d9c0148e4a84d71d5c3a9828d1e3508060c680e31e9615a4003818d00da01bc0c38179040209e41b78f1b1d8a3a4413589df1ed90dbe0c3818d040205e43a88179030e063410082791e9615a4003806d00de277c1b78ebb1d164584794436f800e0634036806f02f2174c75f8e8d04d63d0213cc00700de01440fa82791e363aec3a883ec84f3001c02882791c823b14014852d23f109e600380510ba638f475f802922c60fb2100c36f1e660dfc788418d830e063410082791e350fee19c878f22390ce624682d105ae124c2f286bb0dbd09e673081791c723d2c14692190e1a16f43fb8ebb0e1e1c6401480930a2a001c00c800f00360b5c249854f0ad214ec8a085b5031606240e980af0786164413c8f2a851b0e1c7888373070a1c847774201831a001c028817907f60dfc29087d71c7e00a4040880d0e1e1c3414690e10e3244dc3ed833904021724736420180e639542cd85d304010ce600380731e96145400c800f00360b5c249809307e20ff41008e930ad214ec8a085b5031606240e980af0786164474b8279a5a61b5c2f242018a4201441af8453031e3d2c28a801900360b2424287bf1da20ce413c8f511dee3d742b483d9040109e60c78ed10a4205e47a58ef31e763d042b485171e7a13dc76e82790cd23d0a19cc18f1da2) (q (ReplayFast.packedGroup 6 0x242448584f08f8708c430391188f8312d44fa47bf8c9e43ca3dec22f00491ede17c909f216a08c427845db89360cf42ed84468f1f423c0af465b8cc2196a0e8c3bb077a07423b0d0b522da0b823abc30506022cda3a9c06f03451d4611882e082b304940ac474985c242d40e584f08e430eb41d1806b06e1092e0e382f90002092c0f547198b6613c232dc65b09e11c4624386e28df710ac22346f3839615ba354c30121551a4e3c283188d17472c342c0fd0bce113233bc4b102bd19a6182815e8cab16c42b74647824a1776258815c8bb7123c1f145b98af61ae22dbc1130899165e19e844c8acf13c429e8199050d153e2f687d48a7b192c32a84f08a5b1a9488b408587420212295c2eb25b51416187928a80a314140284523862a4aaa290c40b2539145e015874a8a0f12dc92d44fb8076476a02ec05d225513de3548566899b0c8c37d44278646109a264c6a70bb508ae0b5822a898b05a437941c582d207121dcc321077111ee17992de872f12dc1cb436d86160db20c6c2fb0319119617b8154882f00ec902406580ca48b21fdc50f03150fbe193892c87db01348e943e1809a45521efd28d07bb445484143d7883213021d3d10522e607aa1ccc1fd25510e5e18886d0872b0bdc398909302a649948e5436d895e49221b3c4b7211e42240ae82670da10d2625484be8673185c225428d894a12fa13cc7b702b909ae0498031082d097e18590be840312fc0cfd1150da1064e30b927e83234484260418d8c221b1204ec209041a0274930418785f2493c12b417b85d649320b3c64f0d3505962c786c8828b19348c740dd87ae0f7c24c40bd8a223b3a043c043010e4882042c5350ab102060a5814d0319014e29c85b480a309140bd40338c1e1b1a016c3d90b2100060008c5d1c2100662838018804f02e42c8401980760ce2001c03b0a0e44ca000cf4b0002000c00c80850cee064c631401980f60064003807101da0c9c000892d1d8205e40428003064e00044968019000e01d40388f4b05a20b6c1038187028a142429983730aaa009c028848d092600b4346846d06d100b674781911dbd009e72c84651cd9006600183731e9645cc07491fc800700047a580850a1205e416d814b05a2053400c814500060c9c299892d072e097c1038555072a4bbc490802500a201d407482d105b6081c977891f12460b5c040870f0e1a16f438e80270a4e38bc72c8e891da60d9c34a82851901009e24b848d090a124c7238ecb1cde489c7494003891a000c242849709263d2c04280010032064c77780271c7205140bc800700a20204387910321ca1ff438987750e1a16f4284836d1e46149c75d8535031637fc2ab823904c20ab433882a71db1009e0bc8f4b029a0f7406e80bd1cc2079c02980271d41006600181671e2200cc0b380031e96021400c802d196e3a8429a816f000214240bc856902ca3bbc19283e109e209ac2c8416582ca009a016c0191e9632dc0b380031d76015c00c8f4b010a05e4750802d01021c342de85271e4615a429780db2261009e01680810e1e43840a6892b004e48120b3c01901b60c9c000892d02ce015c0298e5882cf0b441938001125a0b6c103814d0296067c012816d185600640428f4b232e14cc0bc85b902cd067e00c80851e96465c1938001125a05e416d82d100a201c41038187196e059a0c3c5332309059e0b385cb1de62454017916282cf05347568f05005a24ac04081d30e1e02f48709206803308040bc80010006001c0b3819f00a2006400d8f4b010a142403d8e390052020438685bd01da01bc75d85271e4615a429781868403001c03d827882cf014400d8f111c7a24b403a807100523afc74681671cca064476e419f800e01ec0cf820104f301c40764201800e000c0428f4b069200ca0cfd135000600040428f4b07260db4019c5cb1e45000e01980291c7e3d2c042800100660514016802f000614240bc819f1ff63a7c19283e101b609e434583f1233a3a64756816f0a6a15a40c3c5b50b22061c278419f996e3d2a0a2c02d005e05340c985971d3e0f74100403380b2000404281791e9605340cf8033028a064c1ee80dd017a074c0f380810e1a44dc388892b1cbe469478241458066067c02c8351000205e47a58cb701b6020438691370e2205141f787ef234a3cea0a2c05902f2020438790e11e960534406828d0a4a074c05e83c307c248147824033833e3d2c04285090ad200cc2c880b90b2500ce042852f1e9615a40cf8059000214240bc82db05a20534135836f01021c3c87085b901b6081c8a08399017a3c541e183dd0066481419b8e571ff613140a24033864a05e47a585090ad214bc1b783511de600cc46343999e96067c0e981e701d20c941a8808500f60e6472b8ffb07e20e944e6439980b205e4040870f22060d447a5913312561314779803310190dbe00d914884d714bc2b484ed09de09aa0c3c569059212140c3419f9e960214000819f06db001c00c85090a5e006c2b484f105ae124c897836d0bca181c301818b2286164a1b6c0190a1214bc00d856923210d9e0499224833f01640bc80810e261dd438691370b7a1c3c003831f00023d2c0428509092e0b6c24682d1090a124c1b6820d06ce14d4039836f098a13342928e471cde3a4c90a80930e221bd40c580ef033e08e43b089c886df) (ReplayFast.packedGroup 6 0x34247e48d0e9a1317cc6844ead9d5a2f645e5829317d13d5e7ab8d0e8d8b47b40c585150d8944be25c86e0a25b0a7c1518d88a257162c30686c4a22f12e49595109844e09c61848270a20f051c0a48a42a20712742235101847e3fea87fc61723fd3bf60928efc9dc70c4c7714185a4824a942cc83e1030a3a3a684c5f11a1143ee1138ea6a1e731f41498c88a1cf0bac35c50e58c5619fa870c3090622351a0b2c2fd02c9177e2ef87188edf089c1808ec10ede09ba86ac2fd0c061b1a869c2430e79433e0f58569219714542c84ea785de3a9c76850c3a162163c36b865f0de6448a85fc5850b16196a85ec64f22dd3f6e32886e29f9317e46ec4fc58ae207ba7e0c0fd089d3e5e331916e9f133adc3bf4f878bc610c411b404585fa163c02290b09e6701143624f2f9e5e33a47998cda9e5f3e1c7998f2e9f0f362414b8d209f070c4c6f94247844e091a7bfc6471bc13df6189855e9bab0c1c6ea4f7590321b4a7b6c4ed004608da7b3d08f21122e727b1c2e51e793d7630790b09e1b054c8e580fd1e193d5e1498d449ea30bc42dc4f4b9da24314948481985ee204440c869384861a4a7a2c6570d3d00ce24e80329c2f3d0c70b8cca9d4f041c7534f438b52169c65c4f4184660a2279ec3071e770a8418c4f378efa42249374f3385260a6c6864f2f8542350a795c1d70eed3c9e24f8f269e5312c46f14f278b1218343614dff862a37fa791c49f0d921b1c2c18589239d134e2f585f709a5092608385f904913c7e29984f09e370b141444f15884610fa788c60f0d853c362f390949e17063c05f820684870bdc1214f09885a10ac11b4f058c5649ea77ec30b0c82453c1b64ef381fe040c37f4ee983d614547744eef832e081a13ec27d040d3bb611982e09dd718148a64ee9807e062a771d08f2112317416a8b9c9dbf42b485d926e8fbf195c09984510fbe11ba76ec50b0aae13843114ed98a1e07ba76bc5c30d713a16742848f22513b4e30986050e311d4e29a87528acb15940e24ed185de041c0a94ecb820e432a762c77f1d830c0418c4eb785ee1cc48498eb6973b0c445ce46478612191a75fc4d50c453aee3ff86b69d6f119486186b89d6b494c9234eb38be640ba758c30b24e119be298866e848b09147ed473f809a4752121c7312126054c12191ca84e3049425882710e7e0572757c50b0c453ab67568cdb053e3482756c295053233a2753d0cf04913a9630984f09c670bdc7198464808b07c40f6804523d93a863ee8ea1036e06d47d14ea183661f7212ac32b064a111a021c04500860952732ce650ef93a7e18392708e3316c438c4e9b8a7616d23eac2fb0faa1b2a74cc2590092095a74bc30b06ce1cba74ac4b706220572749c2fb0c3a12743654e9186220d9a493c311124d3a3e24d83eb091e113a746ca230b4e27d273cce79007e0952745cc5d0ef938a67148e898a1e142c12d466b8b3602fc10544e789ce137c3354e8788523a1619e90ea9d074acc36e84b90a7f14fc3354dd59baa1b4a73fc17102de082273ed08b0da139ee9548311096e496273cc2551cce062273bd0c7031139d628a85929ce71ac489d4e6d8852126c19e84468ce719cc13740739cd601cc1034269861612dc1cb826902b91d4635787509cd70834103853b03451e4617d86110f21279e4f389e90049317625b8311211e422462e4e69862a4a8a733c2550a32096235ac57b0d691f5612b85150fa907460e882e09ccb42241cb4e618ca20a2272fd09d2395397624d83e28def198c8fd40838dee020a719c7391c6539663ad831884f318e421184b104f1395e17481548f4f12cc3d34e55825e4a62729c4e309d216d2725c2f90c36162c3624e47837206f40d690068df30bdc0a94607885e192430387d6838b071437c4e458b4e35ba631c311096e318c9544e41a11a35ba71fcfc1036e3e5a125c571049538f6185929e9be70c446f94e399f3e06bc7e0492f85ee24ba71bc22d050938460508e1093930bdc4e44e3390161ad2717ce0103763862716c2d503d538a62ab88010a621b72712c2f702a61ce49494e2389620c441b6812518c5387e187926e9c2f16ac6e74e118e0e1192495c2f7125537ce0e382070abe02fc2cd8df3124d381610682070a7601a603481a29be7422c95447b7862e1eda1e6c3cd0d71067695881a5033a01cc2374921845a248485086af1be5380e17590ae9bff198c3714dfb823205726fbd27116dd37ce11690a106261ac42b34df18c2e044c12d47b78b6616c43db46298dca194431486c69bdf151c3414deda15244722cbc61d0b2d16be25985ae9bab1a4c40c4c8182620d8c2374c63a116057262ec397246e0572615c47f091e0faa5d8c1730f7924561838914973b4aa487d892693931ae48628464925f424c39884650d7224b6050857123c924ae849873105f20e5423286b905aa4952491c6b103960b82490c2f90302185412b49158ffe202c485c3670d25242631592be91f7060430a825a91d304648b748c7829608bc84f486185ee21840a948af8aa6185434e4861a18a472a3fec8610ffa306a430c2a50532350a0d0c0730341203631082588ffb0a6c5ec47fb84b60fb422647f78232050a3f7c303060a2c3a126c2f905aa09340f547e79a720a6460547db85aa0b1c16d87608faf08c42f247d584ae096402481888f9b))))) (q (q (q (ReplayFast.packedGroup 6 0xe143a6451f8a3e3ae403b91c50e8d147e0c7851e80d73834035816d0d5e1ac419384f1070b14e43aa406b9c1a0e141b991e700d63852706cf490f9f05b428787ce99ab1ac43578327234916fe2e98e18805b1ac435585d30b9e38340168e1c8a3f1d1c35882dd05a61ab429c9213040e16fa0f3c74d0a723da428f8e4303ce17147b2451f8e9a14e47b482dd059602840f8851f0b963cd25fad2b71a2e337c14b8d5697ab2754319896e8f9f1ac435783271e3d13d627a87ce805700a40158e2a9733169c6544a558d5a394a4c1c6b110071ab402947b79e920dfc70a4775931625e431889828ee7385478c83791df51d562e48f548e9b1ac4357816d064a146c27847478b923c1a047cf4f011e3cc2346c4190af61e62343c4f906ee455a2f7c68722a509f616a827c86930c1c1a444f38b5214b2233c2f50afa1e6220bc6ad0f6d0b5e255915c85530c4c8b940198aba006440142958f061e8c25f424185363b020bec17d209d076e16b82d10509017602e85010e361d520c3c3730006200a043c087209d05f67df8379207d021e81f837520b9019645888b7052622a201dc0572351000e0be808700061a2482740038ce21a2429886870d1a143c286922502fa40fc00187470b7a1d343ba9071204e4004120803b0ee60aa4130821900d2019480840038d121a1c346850f0a121434912903f00063ff4812906d0076480a001d00103b6000a0bec50d0d1240fc3448fbf0d121a342a98019204e48942878687005e0de4338900120e21dcc1308466810f154c7ff40198a12143c2a98689003205f46ac8bdf031a3c4432a8f27153e337c6a88c4b1a9a041c0bb80ab0afe3f640438fc682fb006428485530d1208845fc86551e4e2e645f8857f20dd006628685090a1e154c279868d0d0e14c43448187052a105c00c8bc302fa0a6466a4019882e1a2429886870d1a154c28785090a1a061c14a85ef17aa0a4c80c902b1fee15ec2be80188bdf1a2429886870d1a154c28785090a1a061c1108294882f1a2429886870d1a154c28785090a1a061c14a841704422f0a20bc5530ca2195c34485310d0e1a3428785090a1a061c14a862b082e168e1108bfa882f105c1108bf4882f0c1c25792950442206452a429599be0a5432884d709e6105c6ad8d4f218e169c802824120f9105e6ad898f131a4064817902b1fee17bc2bd8573082e1e243e985a30b6a40b214acbdf19be345c14a9026830f3fac837857d030e312a0bed01920563fdc2bd857d007605f27f5c21f0442061c5cc4467a09e119c86f8feb04ca404291bc68d0d12409a918c4a9239e4a52917d2c9210148b607e844ca22b12ac2609115072d48ae2478481088d48a6185819f8952067a913c49b088d4896344850f0d1a409c0d99000a44702e40f75221897a435c8e5521b8a920a74341434985d60d247cc87c70fa2424c3c28e030cea0c6290cc22d055647fa90ac61123a5483689f8782a4130c5c36e45998b3205dc7fd456f8b0615ba903c31124dd44ae1728f3a9cff0bbc0a94161862205822cbc1130b2d277617489dc8cab0bf48954159861205622d7c1cf0ca9014618785ae806f00dc02842db85b600042b882c903e1027673f809c8ecb0bac3b247ad895e1eb272cc2e91cb147363e3828ca2d7195c23441158952473425f40f58c2e095408a916b01ea1132902c2f5215d468617981549dcb04cc8d049dd85e63b924e8c9d112de277471188769be30ac46f8520198b64b4462051fd88f6310272cce5902a908be085822e8b0343142c051f78e62119405082f903e20b541ca5087872a119416a90868feb0c143fa420189560c4410051f5a1e213028d2c54109e140362188fa9234a3ed27cdd00d1f6a06bc7cd51df891e120422551db85e6054a8e9c2fb0d95473e92f8816833f067c26051cda4ee1f128e1c4a9252946c60b691b0a3770c1c2964ee585ee3162717ce2f037206f477251b58142395a218c43120720de482351b182e207b28d6c4311f5246961bb8faa88630dfc1c29030845f10c4117519f8522050a71bc1331c6d4676285850f04ad40360d681bd20193fbe286834c9f4718cc3208d829f3b0bec96986ca9f3312a41004e479c8e3e740d781bb1f313e767238f9d03563e8a7cacfef1f36069c7ca4fef836a06b47f75199a2fa23f28cbc11922ed464633c87cea31f12ac385815a816f02dc012518d8a2a48c2117c22f23bd462e25592c302b51d2617c8748a3131ebc21e51879aca315c23d8aaaa30734943238d84a29f1cc423d5149a292453c573829b15b145f617482e705d629ba8bdc12522ed43c6878815ca2ef12ac961815ca2e7196c37147598d5a08b43ac406f85aa0b1c12e406d80da01bc71b5171992a191c63f47bda16a1ef4170406780da019c0a1516d82f60bac85551638956057a8b0c4ab060a457626090f102bd45560d78064a29f0a9414c8b3884df0c04137514d906e057a8a4cadb16960a7459651478956056a8a1c4ab060a4b12406ce67101944fe3d184c2a27b129422e4b9da112423c0e38313173944ee768917d0c8d3a963028ea49e2312747885137860e0c145c4459987da4a942cc83e6a26b127489186c69f8b0bdc398909308ca1ae40508fc49d4f17e47535133a1761ae2898c12f032e0a2a7b6c5090a221a622efcf6d0bbd3f2628c86229a13) (ReplayFast.packedGroup 6 0xae0158c1b0a9636b2015c5490a8e2fda014c02900563cc2017c7c7210500ae01d802f0e7e00ac30b86ab0d5a00fa015c02f0e7e00ec1288ee1243a1abc16586ab05b2485c1a7880d073a0e6c1c883db07b219c470a8f491e323d3c01581bf09e900fe3738f60807700bc1f6803b0a360ce4241849108960d3c1ed83d9007d00ee01783ed05ba0b2c01d834f07b60cd201dc02f0e7e0b2c16c91fe805b0bdc85588fe8053174c014802f005a0e7c7a4402d805e1cfc90b802d02260b2c16c82590c2e15747a4402d805e485c88280290a36124488d8339235d00a6014802f0e9a174c0f38f1d0a5e172c792402986a2101c017874d0e7e146c19286b10d5e120c24880290a6a450401683ab242e014c71782510075014e2e985d11eca3da465b87971c8500b601780290e9a14d42df4029805e1d3428d8029005a172c70c852f1c4100a62e885d30b963d54017874d0a3a01ac356852f1eca3b1c65b8e430052459c02e403f85ba0b2c0f8403b8672112a017c057005e1f3c01f807b00a6101c1d690f4805f016402b87cf007e014c03585cd1dfe3b1c01784ff079200ec19b405981b2015c3e78f650ba6014a01fc03f00b21f3c029840706fe17441278f2080b3016401f8f1d00a600fc06c85cd1e41016602c8085011e036435888031eed0366029840706fe093a047c5c700a5021602c832700a6101c1bf806b0d620b7435782d302da3d9477f8e19196e14547218cd509e20f2c76385391ed208240fd8091193d01667a485cd00a7014c02bc03f1e31014e3e7805713063da402c85c500a5015e02c85cf00a700fc0298ef11e420214703918d03a632dc71d803500ae3c74035824f07861e543c6871b0a0203847314085996e38ec01a80571e3a01ac35886ad0b923c941278e9b07863af43ca803b8f1600ea02bc51500d6023c0428e0700ae3af420e911080af1ac435681ad00ae00ec38685bd0a4e3824792408580d60b7416986ad07420214407855d1d7a3c94104851f03563cb434a8eda80a71f3c0298f4880bb06b402b91f880a71ac435680530ea9016635886ab06fe1a1c01f8f130f9e149201fc4f90d621ab41ae8e0900ba0dfc127803f0ba23d9201fc05d06fe093c1ae805905ba0b2c35681af01b202840f8836f007e39da1b7c5cd06dd06be35882dd05a61ab42da85bb0a76081a06cc0590fb214640d781bd01b237f20d7c1af00b114660d78e3086bb172c02e837f049e17447bb4195887627c202cc19500b201741ae419580b201741bf86b10d56143c0ca85911e050d7677a85d31dfd0656287805d00b23bd435886af02da170c783852f14aa13c202cc05d06fe0c7c03586b10d5e1aac356816d00b200e42fd84ff032a143c27c83c917e2301c46288bf18120cdc27887890a3a15442978531180a170c2b98f810c5a1f4a0cac5fb00b203f402e837f09061aac24881950a32113c31e85cd1e7e10ec1ae463d9e6a3dac1e4843b17fd06562fd84ff00b200e402e837f063e01ac35886af0d561ab40b687151e6a0f2460388c5117e302419b857309e21e242e1851d0b7a3da43e991410a6e3b1c7b7863d03291c562e785fa8d0f432c79c45fb80ba0dfc1278f4e80b3120c2488e81243a111c02c454f88262ff2292c5cf1e69016602c84f980ba3cc21aecc130af62ffa127c6b10d56432a02cce8100ba0dfc35886ab09f20f2402c850f0b223d3a02cc3cb07924874035824f06ba2fcc1988333027a149471a8e4d1c8637d433c80590e2a1a1a292d21d196e3b9c7b28f79232238721aec05d06a20e8a127d21d00ba0d4403586ab0672093c28a835d1ef113e6740805d06fe2ffc02e837f0d56301c3568c09118a01ac5f883510d621abc24582d305b212440b683a30a1e484427885350aa214c41438c0508d22f5c2f88c0106161eb21aec3a306b90dbe0de8e1c86bb2fe45f985fd1785017602e80f58d561ab4375405d81ea01747b98f851e1e0d742e78f7a86bb13e403586b10d561ab465b85150b2239d472883c303a600d419b87890f1a16f438d85011ce21f642dd8ed503ea455219cc049241d03d602e85c91e91017635886af090605b4287833900b2017420e808f0ee61544278836f003e005c1fd80f506ba3d6c3478f6086bb1ab435885b51eaa05b435784f10a4a0c7c03586ab0e8e169c2ce835d13f627c441087930bf6153a3b9c05d0a1e10740478f4f0aae14bc2e28f548e8f1aac35689ef145a15ec7a7451f97f616a45d6405d81c601721c2c5ab0b52369202ec0e90a1e203c16982dd041a01ac02e8e491c4e07f41fe8ca080bb143c40782d305ba083419c806b092a0b2c2458483092201740f891dd001e386c1c28e6f1e0e3c047bb405d8052143c40782d305ba083403586b1092a122c24186ab0922023c2ac8e7522220f0c28e81d3070a3b3473781ad00b90e167c58e5b035a07ec5d6433981d63852047c6b10d561642035c08f00d60dcc19c92170ee50dfe24a848307ca32dc1f1433986720dfc024811307f50ce61bf83730aba023c03583390e7e1dca19cc48309220ce21bfc37f011e01ac3db8f1c86ff023c0358e1506fe3c62047c0eb06e601ac24a848309220e141f6873f220a485c05c819307d215742b88f191e920dec04743859df63c641ba8f3080d701ac3e783851dfe079e3e781e707d90e1603583730a3e)) (q (ReplayFast.packedGroup 6 0x208443e879d0f8a423c3bc816101360ee202cc325064e46b47da837309b6138c02c433b86e6107a19ac4db09c60dcc1928327235a3ed42aa84e906560954223847d093a16447db8335030e11a219cd20b02f90cd64f2857b1431081625c820484eb169c7dc4195864e0c940ca8fa91f560dd47d64195864e0c9419a8327064a40cc1bc9042810f12ac18491f480730c9c195916a803f00e400f837309c6136c193832504ea037c09e8139010e065481990311fd23f3c1bd83f12072156c0c3903d08de24a20cac37309c6136c193832506720dd41c08fdd1fa2411c407855b0d1e412c826844d07e6065219cc37309c6136c193832520863f4c7ef837720a6203c2ad868f20ae416422683fd032909d601c801f04ea3eb4193833706ea3eaa19bc3251f5109d601c801f064e0c9419b82750f8e130c19ac38306fa40c213ac2f7064a1cc4849827508ca23fc050857107ce231443c899509560a5419a433780720bdc19288d5111226c419a877f0e62424c23288ff0ae209d405083e713d109d61928275072240ca19ac1b911f900e601c806a837f06fc37c42d38b0211ea0d7c2ab1c6d00e600f8373083e00e416987c7212623fc2b881af01d203ac00f8329064a0fac24d847d13e20dcc27184db064e0c941959031235a40e41a98555030e11a450042d3880e130a01cc40700720d74128d09300a500e60d7801f06e6107c074840700721f1c26084a7066a27c201cc3c3064a1cc484986f908ca472c47f80fd0072179c28185711d1e0cec3c6871b1106268c2809160849f05a40b582c0835f101c17b8f4b00d6130c3e39093249a06bc84988ff0ae227dc4a782b10f0e47dc48041af880e01ac26187c70e621be484991cb087204043e28f4b028e1a8c253877907620edc0d7840709861f1c84988ff0ae21cc423286f900620774050831b015e1c5c12891e510d62074127894684a30c6c431881b11ee093e37880c9228506be203806b09861f1c84984a711fe15c417b924d1e9606bc48c8937056247dc23388ea835f101c03584c30f8a423c892821910e9023e3bd88fe80d726c411088d4803f023c1698337067201ac50281af0fc6093c35984e909b60c9c011801b002e007c20e80eb01c6279c4fa85911d9215ec82485431faa03861fe85d480d70ce40358a23066e0b4c04780230036005c00f80e10936279c1c887e304a2005c011801f0036279c51186b309d2136c4fa80eb1ca616442bd85a720c50946764854313ea15ec2d385d480d70d3c19c8327064a0cac128873d01c211f40358a1108d24b74331811912fe2224184815c81c30c9419580e080d7114c04784e309b60c9c192806b06de155c07583a886df138c26d83250aae1c8219ac325065643ac06c825480d70c9419c82d3011e0bdc35984e909c6136c011801b002e13b400f89f500d610744f38591076216e42bd880710121e8438383d50df211ec05080fd0f9a113430b91ed03dd01ae19c843305a61acc27484db066a01ac2c8857b20a90816193832b04090d3e19c87c111110ce6169836f069e0ce404783250f8e1cc4849846511fe02842b8841d07cd0d3e19b834f0f8e0e46398909308ca0f3c47f434f85a60dba19cc2d309860cdc19287c7035e0e7a19bc39d066e0b4c0478325069e0e4412887c707420ce21c8c3c907210e861d084c087930e7420e808e84ab126c12a4391869e1acc19284a11df63bdc854434f85a6051c3518329064a11f4251834f09821f143e3873121261be423291cb11fe02842b883eb072210e43bc83c713c213a42718327064a40fc81883f520761b642da439186520c9425182d308fa0d3c26087c7212623fc2b8873108ca02841f582510722278a1d0c3270656129425384a913e608144fe439d85a60c94819433785a60d3c19b846506ff1cc41aec7c709850cde050835d05a60d3c04786b309b60ca4276832506fe0e741d089e12252188419b89f087430b4c1a7835d01420dfc1ce832505ee129c26087c7212623fc926857107ce0e7e12889e2873b0c944f589f707ce129c2b8839b8982435c47f437f85a60e441a7435d85a60d3c047837f0736028420e839105a60d721cdc2d3069e119439887c706dd0e4617b868d0b7215ec23b877a86ff0b4c2b888ff10121e8c1b7c4c10956129c43e435d86ba1acc19284a1098609443e3435d86520c941f589eb06ba03f471286f913c61ce440591cb0bce09521aec35d227e20221aec2f7064a0cac8e5924d0bce113c4f1434f85a6023c193832503ce0ce64fa82f70046006c00b801f083a4a0c4f343378be240d2169c2d3011d0cd6502806b13d10b66183831885a7101c127427585ee1cc484983cd08c909ce209841913c1094639890930d161be2127c325064e079e04883a4811f274c0f3808f098212ac43b408f85ee0c943e287c70e62424c37c91cb01fa179c22689cf035e4934819808f13a9079e4e981e70f8e420c4e641e7880e0bdc19287312126119447f80a1079a15c41f389ca81c3038422341bfa18a23fa0d7c73121261be421d91ca81c3112406cc5e701fa2182047cf4b12960ac4847887713a6264483f80eb0fed021605089c880d70ca4192832b0936111c72e83e50bce15c40508e3280bb09d41394059830e155202bc61d2431014e17a857d0d7100fe2a5854715cd00ee20c84131b29) (ReplayFast.packedGroup 6 0x420416c80fd052216d604881428b273b8c492458189b615548448e9f1095158e26d822110b9156e4988b9d12f1155626d822111c914ae07e919e8a331e1427ac2e90481138e318929489b714644e3852b00d6005c04884e309b613d228cc8750d9a15543e290890a324aa22aac875096e14ac0358091064e0c941d2841d07ae2652295c0591321149e3be88fc8a4b1bb43dd451f8dda059228ec41b239e141228dc307064e4a54315846f023241fc938887c85b30ba416c4519938e169c4ce450389521412279c30f09e513fe41580cd109513e68e7924489d303f40a941b78fba06cc0db81a7200d128687486b687b73d9c86c43298be6488212ac329064a0f9412a83e680730b7401c417d82fa1dd4514864114290f561ea89e1082a27321eac40b081e272a1bcd037208a0de47d9432b861614b213ad1332551095627484db09421652102c0bf014203b20bec7750c6618e450e4039805207b200dc4e909c616d4195840700d601642cd801b0d5a005c27c86ef007205f41ea825501d613fc25590a91d92107425c854304ea140a01cc06b002e13e4377832b080e01642cd803909fe0f6c25384c10f8e424c075841d1d92150c281801f0409140e03584c10f961f943e38731064a21544f682e90baa05541e7903e89ff276c00f884489f30cac02c84f9083a0d7447c44f980d6005c195841f09c6136c19580eb09eb155c76444ed85e607740aa44a3895212ac44c42cb80520b7416581ec865701ac729801704e601644c88e5300b201ac4e68413002e420c3e887850f8e1cc427184db0aaa2114035801700b2275400f82e92102276c12080fd12de0cac4e78ed120ba252c36b82ab203d128624f85928907106429643a38232021a139c4e309b60c9c19285570745081642a8847026f0bac2dc4023a5923b4200bc273026e005c24189a2802f081400b89a90442233200bc273026e128c01180170942210c01c8791022e251c0838fe28943129413984a3064a12fc81f87c70e6208844178ed1210222b421d861120e109ce13984a0894709cc37284a1937e088447044838442232a13ac01f04ea213442382eb094a1a32220c6e502c90dfe157837e886b1e843e54431a2420c62201d14f0f8d0f8e20584c087b7212c00f89fa87ab0f5441543d98b36100a1eac01f11290f2e20683b124790f262fc90a687733b443d984408753103494e43a1a13a23f21bac30706e90e7e0da8fe4873b127c3c843918c220e0617d825886ff08b418a8e6086f7179c872437585ca3cdc79e436f844e0a5c1b3c63904e10d7619483250b1e02e4868432b864a0cac1a7c49d08910cee3ad815286730dfc23d4337861e045218dc3071f3109ce13a801f00b2211413982eb003e0c9c1928091074a214c426841d094a1a344234273803e0c9c772883d040a007c18d827310b10c6e00f885284e70c6c1398293053222b2139c4a906020bac1938329064a0cac760852b0efa1e0c2b890890f464a54260862b080e11a423e83e304e50c6e254820505d6007c35982b10636380c2f383371d821df484492950c561bac34d4337803e0a64417431b864e3b9410287ff10161e1418d833705322394180836710550cde1938ee510790cd608c907e86373b0418c83071315053e30b85b6807326c413a89bf093e265420c8843093a268c23e8327065600e44db899d07620c6c25389a9097a11a43e287c70f9218ac84487310e0642dc4e3866312d60cd40a7921b1175053e0a384350ef20aec7af814f0d7e3d3219ac275137e00e44d8849f132a106423e899d094e12f43e2908906560c9c18d89a908d218ac85b89c70f8e1e7c1d884e309b60c941e8903f0dae40ec2e0855720710c6e13a89bf093e26544d88419133a0ec44218147093a268c19284a508460cd425e86bf0d7a1f143e387310ef20aec7a68f591df2053e1e7843b029d00e64d88275137e127c4ca8419108612744d180391352129421184bd0f8e0cd437289c706364b5a19ac9b104ea26fc24f89950832129425e87c5093a268c2118843028e3d7c3bc831b8762267201cc9b104ea26fc24f8995083211f4193832b040a11a401c89c70c5648a44b54275803e210a12ac0e9000d065685d817a82fb210c00f89be80b30dcc26d84e3064e05f402c8559208d0166193817d064a40c402c838101d6410a0bec37309c6136c2ac8059064a03ac0be903306ee414a0bec37b06ea40e202cc37309c6136c193832500b2156421841618972126209bc60f02c101661b984e3064e0c9402c91ad06723ed202cc3271f56016409b835302fa09544f8417d86e6107c0ca4161864a0cac8814137864a0c9c0be8fbb066e10ec7c6837309b6138c1928327235a3ed42aa80590d123ef41938fab08b604dc7c84059866e0c94193837309c6136c8d68fab1f763ed42818555066a01645088a01086a05844f984a706aa1b3450888250ce206542038325064e46b47da8e0f1c260c6c0be8187097a1b947de87c50f8e26a450c85d70c861de484982eb0ac61ae20b0ca1d09d2138c4f985b504e9016619a84db09c60dcc1928327235a3ed42aa8671032a101c7dd8fab1c1e384c19b84e906560cec1e180591f7a11a423784a3097204642da8fb91d1a05844f885a7141d05862eb85290a0610d418d8161104e190c2cf89fc82c30c6c2d3859d097a))) (q (q (ReplayFast.packedGroup 6 0x18641780150866256c4b080610fee0c140d38291022e465c27241a792b620bc00a843312c201843fb830503b9045e4ae8173052219d418d852312c5018640f816310c2380c3ff908f10ce0c14255815f20fe016c010c0ef0d79005603087e3002a256c4b08e0310121e8c25f84ab10cd00560308021002a045c41787e309ba13bc31387ad034e282c1d0887e834f041c7f0406189ba13bc313882f05d205bc42380611416258476887310efe1f1c1468a17108a0c64148829308a2261a030c061034e219a0ebc2991151069e174830509560a5418c82911152086c14c88ef104a24fa030c021002a045c7a5884b11923d2c174829f048a018484087310efe2132030c29f1e961a8c174814702da040c07f81a71fea08f4426877d0efe1cc4849846511fe423c411816310fe0c14255883302be1ddc03081ff0126075c2b2484d91fa21fa122c16f02da3fb4122900890973d2c35182e9028e05b414882af12e60c047608227005a39643be877703ae1f3c4824847905e28844ad8f4b1405211618288908f5b28944ae8f4b140d0776174816d063220840168e590efe07747e287ac90870a8414d893e907b088442d483ba1a6057241bc2930d530bac35490ae906712ac3b9482f844220b21d0c2eb05420e8435b482b9c06209e86b828c904b0c140b78173097e45dc3e3811921260a1487382c30ae246c2410ce5f063109e60928278903b0ba440e466b924e19ac954481d89560c6472c877d0f06028484787a302be130405f840701d9206e182830110d920360af80bf01d9200e25486d283ef42243bb81f70da507ee0fe81fb1f991fde44585f310cd1f8e3f18a2512c217e450547e38fc625442f8895c8fc717cc2fe8a068fbb163c17e91b086970d2c22447db92863d444c947d985261f3e7e28ec48f9b089c76547c18f0a23f23decfe71ff1114609984508f6f183c84a4667897242f2272c4e502de13bc0b9828505160c5433347b38dda438a3d6c90f11de17cc4894797895612dc25a8dce8f2b0b0c1424793852644223c7c56722191e3614990fa8f17103493147898c3a47823bdc533236d02f61068563040d00e611680430d5e00a401c80bd04ad1dd609282970c720c2484d4773906e05723b0c14f220a37c23aac22d055609623a4c6a30eb91b9e1a984048adf1b9c39741cf839e15ba3a3d09122491c8632f865907a901ae0e3806a8e37071c876806b840e42cc03581ea86770ba419d82d88e331cc48498f0c886b423c83f43d1886a0f4238ac73121261be485290ae8dcf423c89243b9820e0ee20f0c1e103ca0b822b4c6c708fa121436f90b50289128e17e90d50caa438c2c283d484c714dc8718569094501c6038836a845715a429c83d481e303c4131822b0e5204a21e3ce0305d61ae435184bf0f8e1cc48408465020210e40828093237a1bc41e387170a011b661f383e11ff51a2e40888170e621d0c34546bd8ffe202484787070d17057c135c6f904d61192154c423094a117a00bc01705511a2600b87488d0f005c7ce465b802e2ec2321c0170f7918f600b91348c43005c75245fb802e42fa2ebc0172185172600b8f228b7f005c38c45bd802e3b4a20bc017082d16de00b87608b27005c3ed4581802e24822b3c0170cb5027600b809c828b005c0a24563802e3b3a05ec0170179156e00b85668a7b005c29e4555802e43ba28dc01725a5141600b928889ff005c8a544f1802e450226dc0172245128e00b911c87ab005c2784025802e00921c2c4b90c9e1b6a1aec785064f0a4c76041b380520c9c70081b31bf10c9e01481b503723a72192cb5b14762c6c7a58b5484ab14d403440f581ea3d820f3c38517323282036cbbf17820a6c5e64043802e0c4c0e3822d2142231c0a682db008600940368eee816f01341f691e523a9020600b80b3016d01ae00b85151d9d00ee00b8081000d007e20d803a80372b048468ace802f158c03584db060a005c0f3825505d2450c18c80bf054a0c9400d821f113d006e00f801b251e2292192c21909b5095603584db043e20cc8a1801f003602fc94784ff1075079e03584ab0529005e26d806b003e005c0f38219126d079e035801f002e136c10f891113ee01ac00f8017111e12ac26d83050036104c261928f0f8a02fc3c7417d860a45da02cc0fd2101007e12a81e7003e1554315817d00b22f520bec17d064e04cc23742e780a2422c8924273855647aa0bec1e702fa016443b417d82fa09562aa806b0636136a0bec25500d6007c26d8555094612fc3e2908902fa098410f85050ab6241a12ac06b09b6450c00f85550c6205f403581e713aa136c1838255081e033426189370f8a1f445ce878512220b9c18c82911dc5095600f855513ee18c44f941e780d6136c2aa84a304aa101c26087c5211e422428d84db0aaa0c1c03584a304aa101c26087c5211e42248e181e702be41fc8dd801f0dda0c9c82783fd1251079e00f81e70aa9095600f827283cf223c3188886803f007c2c087c500d6128c19383250982101c0f3401f80b221142c087c50e5e016426d806b09460ba400f81550982276c050840707aa0d7412a458180b2136c2aa830700d6128c193908f2112470c369862b0ac6057c83f811908de16044e882af03fa164a2c0c06b09b616042aa908f0ac641fc08c84a3097e1f1c3e887310f0a) (ReplayFast.packedGroup 6 0xc145e58c0b096a20ec3b947b789561dbe336907e88630c1452f8a590ca212d452e82890cda37ea010c31325b2071c10381970de61c6c3a682db05c20b8c876859b0042298c62e87ff14ba46ec2e886b880430c4c96c81c7040e43b401c81970de6166c2188021184510c6182826118c64aa462e881710321cbc3be8743114e22ac23286f905b2249c04980ef00620a9c02d910e80430c4c96c81c7040e065c37990ed00722f447a58c15067e306460f84b1060a0c4c96c81c7040e065c379871b0e9a0b6c17082e3033219b4346876f02ba008407e811909360a240a1864b01d63fc42188345017a07ba3b7c1530e624732345c37106264b640e38207032e1bcc38d874d05b60b8417190ed007228bc57381c715ae0c4c96c83c715d2081c0cb86f321da166c3458aeb060e2064369833f095e2b8a345cad706264b641e38ae91e962b8487685bd15be2b948418413094e1e643e3868d0ae21cc47e28add07e31be439f849b18563f021b8c31325b2071c10390ed00720f1c3b7837115d228bc56b90ad10121e8c56f908315c90dc618992d9038e081c0cb86f30e361d3416d82e105c643b401c859b078e0c141b883f10f6e2f4445388ab149e12dc3698c6318ba205c39787ff02a61d0c0bd80ef124e016c34547b7860a17cc15088fd10421df47718a6287e32f3c6128e8b1ec50dc6182831325b2071c10381970de61c6c3a682db05c20b8c876803903320f1c3db8bcf181e0a8425a88fd0ee61df43c18119211e1e8c144815f0cc61b5c1b8901d07e2130c60e47b78ce20e845e388a71156293c25a86ef1796449c336907f2106104c8b08bc900b61f1c415811d0e6217c413547ad83de1cfc1f3476f86264b640e3820721da00e41e38bed1782294c5f190ad10121e8c8418be88e9b0c4c96c81c7040e065c379871b0a0a052c17082e3017202848768039078e1dbc5748a2f0e9a2b723b7c76f0f5a2f3c53081550e5e0c141898e591dc60a846128c21025639823d6c76f0f5a15ec0108c028f5b1dbc18989c914ae293c2dc87ff10163b8c3c28a6311fa0a840958e6114bd1dbe5f68be114a61d362bd89c88e370c4c35786ad21da1ac40e38207218e13c2379c313058a08cc11a85050e350f1e18981c7040e065c35582fd078e14140a58eec878f0bf43558313038e0b6c885871a80730be401c402180422f141e386bd84322eba010c4ab097e1f1c398802117fe3b4452b43c7895612fc3e283c7180e1bcc35e8bd70522087c5cd82fd0d56230402146f3860a12ac0b882e914ad1af6847829b0c8e3a446028c011812177e25c864f0dca0c5c36f43c7860a12ac25f821f0f8e424c8bb8eab00b600845ff88bf118605241e38a568baf0a840b84593859a153e158839086cf12e42c940218a9e301421988bf11860c142558367180e0bac1d0821f0cda175c5e28b9b02be41fc14d811305f2016c5eb875514ae179c701802110c10d9e2a78c05093a177c2eb82b705ca2f1402b878917ae0d9c60045df85420a6c5e2805717ad175e47e87830f46175a2a7c54f18120f7c5fe45d7a1062ff22a7c5d7180e12ac10f8b9b0bbe2f5c18a82af0ca219b483f811905120b142a784c104321f1c5d78eb714ad19b639e908f21261f14313d0e70ba213022efc5d7180e177c83f80870e7a424c2f7c5d121cd177e08c81250cce30022ebc1f905fa087c5cd44dd85ca13720f0c02903c109e6184827889c712a427143c9820e0f2213ec2cd04f9164e0998f968b0300a48ec4565893a1eda02bc2fb00ad0b7628585ee859f0b3c16e455b8b0e1bca277c6ab1bd913ae189855a82e705cc2ef44e58bae059226ec2930edd120e18b8e8288a30ab42c044318e9a475a1ccc2b121fd0cd61578f4485bb0b742c942ff8dae45ba122c4b92226073c39041ff89721c8436f41fba43a07ba0fcc6e5006507a6771877c83af37c41f6814e82e310c425f416f85fa163c92e416d83f63f5c0fc9014802b00540b682190442228a0b6c015123a085c45b4015848a05b400a883f02de1f744dd8fc50f8e266484189ac82df07fc27584dd02e205b44c981d702e220fc0ff8571000205bc0b980a103d227244dd86ab05c20bfc18b89c301b6082c4d6859b090507fe0b68171107e46c40f7908505fa028405c89bb08ca1ce440587da802b091411080151059009e18b82e0802b088400a802702e205bc189820702da237417e806581b607aa013c17302da22c401382910536019446c82f904ae184446e40279036009a0ebc1eb05fa1642013c17102da237417e81d703d50056174816d02e208840b786b31f8a009c39e877f05860be41038015017e0cd41cc881b03fd0e660b78173073219b442d88d10232451a1ccc29111fa20f219ac2e90fb1091647a82211139086e1cc8926804f13ac26e817102da07ac01391b083ff21b48b1897c83bb089c77e41d7814239620d3c2af0fbd058e17b82990631045e157845080c3172c2604015802a10cc417895b12c2018408b81a70f8a1f1c84787312126420470180fd0bce075c4aa84a5103e058c433830502be41fc02d811d04d5069e08b816f055e11440d341d78852425432b886708fa0cd42364117927e075c1748ec10efe1e0c3d18117129a126c38c81a7851a255208bc2e902da0b4c3e788ee80c32584417895d00c2210c49f830103b9)) (q (ReplayFast.packedGroup 6 0xc7418f800505723c5c77c88b922b615247a34005907212ac3ee84bf0f8e1ebc191831d087a179c399873102a603f41488005054a0a744a281d512d1001645c883909561f7425f87c70f5e0c8c18e843d0cf20a442f387330e62054c07e87d10f0a1f2c3cd81a908a6002c0048005063e0904094872b0e261d2c1c584c712da07544a444c78fa21e143e387310f8a423c2634601936a088446d45ff907212fc3e387af109a0c7419189c5141a0ae4399843d12ca179c17d875513120a64471454d90723d7c3ef44c790721f74174830506320e4e83f908105220af608c87d8836318441c941a9835220e442687df03620af421987dd10721f7c15d84ab097e1f1c39881530f8a1ed40d486b3109a134400580050646132c263831f0e8a44f432287ed0e4a1fac08485ff0a9a26d415c829f11b515363078f58857b1f7441c87df057612ac25f87c70e62054c3d787c50f6a06a4359884d09a20c8c265831f057a1d1489e86450fda1c943f5854d1da228344118a088a9b134418e800b000a0c8c26381090c0210f215ec84d0363286c4118a12835320e425587dd063a0c8c0d487df097e0aec3e387d10e621ebc3c2815301fa06c415e8827134e27fc15c8241087a0a444bb85e703a90af63ee88390fbe0aec25584bf0f8e1cc40a980fd057e45dc08c87d10f0a1ebc3e287b506460c7c3a2913d0c560af44d0897505723cec18a829123f6254a15ec839063a0c8c15e8843087a25a44a285e707270bec3aa41b1907221344e28675143506a641c84ab0352269c3f182b8835320e42558745051a1f7c3e882bf05761e140d4896906320a9445941a990721f7c15f82bb051a1f443c287cb0f36015c4288f3b00ae20e418e831f1172214c0d4898f0a9a106c1c441a9863a0c7c0488ec31e2e3be470981a903620e4c39f8ea890a70c7c8d98f1690a30aec15f894506320a94455484d909a20e425487dd06460c8496b87c709821cf440888732552249c1f9899a909b20e425487dd06460c8496b87c709822044183884b8b961b4a424c0fd1cfd08d611a9238904f27fc4ab87338fba3b4408387330f62209a324c6530c920f52423c0fd0ac920e641c89ae908b10f407e85e70ea9210e3ee832307712106048833d083a0eb241fc2e9024a12c43b9442f885e1f5a2b5c56b21c520f611382971d4d20ee2c586ca907308844694833883a3a12418c6d704c520be19e841d24560f92416c5f30d5120ae253887a905311f436f4827863a0c8c21f47e385360a844bb805712ad1f7e1918321029212ac8de47dd90521f7c18887df10a212a418f83210fba1b4c40a87051092104c1ff47df9082215c414830510a212ac18f83211092104c3f184c30fbe20e43e280bf062e1dac1ff821f0b3643b441848238dca3d7a33aca0d057b129418e8323097e208c15c87c70cea462215cc323064212fc15e87c505760ae43bc4825904e1ada222c58f216211148f142bd86460c840b882bd057e46f2411c323063e44f486e828c903f046478d47e3861a1f8a40dc555004a0d1c22447f78b964aa23f1c0cd0fbd1f862cd928e8f1f169c6ea43b98bf20ee2291c22d0556148a042c33d0f1e179c2ed922b0ae2021489447a7881a1e9a3efc31f064212d487c815e8fbb169c42447db85d623f23ecc0fd0b691f3e2bd88fe8f7315ec047474586460c7c092845f0f721d1432347c18e7a4492314c2fb0c2218a23dbc4a702e10e062f3868285c70b8c51a421ba11e422410d41d5845a0e020e2c16903aa07123c7c49b10c2472c07e88091c223fc23accd091a1a375c2fe8de68e9b01241fd4211859a08422afc3170abd1c862068e9f0b4e1f821e3c5110ad60f5200ac015078d052e00a814a83ff00540ff4245802a091238fc0150f1d08ae00a822a8de700543904263802a098a251c0150945010e00a8042810300540404017802a005a343c0150d0d18f600a863c8c43005431045fb802a17ea272c01509c9172600a85c88b7f00542df45bd802a16f2228c01508a1159e00a856689df00542774145802a0512275c01509d514f600a853c8aab00542aa451b802a146a282c0150a09136e00a84da87ab00541ea4025802a00920c4c1e103110a0614086c6802b1bcc10e80148943129c20784a08de722dc379821f11391bce0e9801485a30b4424686e08dab404480081a91f7d1a2e17c87588b03423c8448e95250a0e5a218c49f0d9505fe0bf865a87e303bc02d86f087b3016c04990a280ef01dc2c043718c9608d4144433f817e0f620c3c69b030e1a82171ca47252229020a5c14b0a0a0b6a01cc30709523dd2010c31325b2071c10381970de61c6c3a682db05c20b8c87680390b360f1c0e981f506e2008456d8bed1782294c5f5833f17c62fa425a841321063d2c34687990f8e2f945f085710e623f142de83f0867f2fbc6318bed17de0cfc5f38311096e22e445a811902460474144862b0daa204440b87310e861e8c23286f9124e024c01886f50de21c7c38b80d1015e0f8c5f4402186e20c4c96c90ed0b360f1c3458305004230842188c25060a045460e443186264b640e38207032e1bcc1e38651181e307414484b521060464878402186264b640e38207032e1bcc38d874d05b60b8417190ed0072008421887b702320a243288bcd181a306c84187c70fa2090c3e047b78f6e) (q (ReplayFast.packedGroup 6 0x18541ea48dd8f8e1f6684987d891b70bdc34641ab8356402c0d68fa6835706e40d548d9882613ca46ac5490cf51f6693587d8866f16a419b48d3883613ca1d3d105074e07b20dec1bd035a404a165c1bd036a400a02ec1c703320b2c02e45318a62155a468c4a724c511ce25c86d708e5097e5a9825f16b923160cc88c484bf097c93846bf8d7e161491f41618d5a05821a7c429069d23362848ed88a630d84298846e83f7163c0fd90b0919712e46ff450d87560e942868800919330ac91348c58cca0a2a461c7e91d461b2a2c8c1f1118216422c3d0f5238e0a2a165c6af0b0e0b2a248c4930921173e09681428b8b17142e7905e8697184c1a541ab83563e7a460c1f10a2a07aa248c4911f0e0b8245fc5a916e90bc617882ef15591c2638487d09177106427948b98cf6099c3414789893a1e2245bc843242922ce25c85850b16105c379911280eb10a4234807522dd22c61838301167911d623a84be915b132c65948ab8a6611ba454c2191955229e24f8686914b1cc401748a3894e0ec42058400913f435c84146638972198a44ec5bf0489198e331889d1bfd15ae377912689df15ac27740d99cda0364743489d88de166c1a8840491331bc438b4897889a44140f74895968a2c647688a38912710a424e82fd0c1e159488f90b1247522467688ce2911f11b42348131238922366bf8cef1da22aba445cd151bba3b4456848899aa22a7c7688cde8f5b1f1c3e887850a7d02ee05d87ac8b8341842e0906490770bf4306883a8aa30bf42a8868f10861b2a442c9df230a2212013c6ad038e009a443c305225501260f881ef009213fa442c1cb03e1220e20b809c9103326463f829718f521fe2558b5e90fb129c2ff487b90f633ac6c785fd1af521ee8ac8ced0be233921e8c3b107a121e677290f5022d21de18387c512161f422c6c47f23d1161e2c6858707a921d630890b090e7027c96383bf0c9121be2a8855307a921b61a2922690d3423c8448e95072e0464315886908dd21ae6b892451a3521a686f866a90cf04cc139432785ca0c9a42bc13110ad218e17284c122423cea42ecd671abe4a4467047b786021eda42dd2d11a4921662658b1e8d530a4c2fe86a8832710a424d819290af04b40124855894e0f8a2fcc5f90d05214e0cc85b680670bf401948518caa0512326c1452411128e3728655094643542df864d2411213637284a28e5704a4395800c9087162c2c283d4907316ac3c5482b9cca13d2413c7d106bb0b941ae48239b0e3e8c68f453f85d6090c47e427f84fe178429f47f185de055200cc69b030e006435047ed8ae230aa3f5c34708991f8e19783d28fbf44946b6474589561d123eec6f50e591f6639890868fa742b439d91248f3b152415186828e8b129c5b641c58d5e442a002c00503890fc600283f087b300141ec426b800a09aa041c0050105134e00284d28e670014779400d800a003237fc0050dfd1bc600286f08e5b00143ce46fd800a1f4a37ac0050df91b3e00286f48b5b151c34045298b5a1b3c29483fe8e4b0bc434647139d6e1f1a37bc22d072919e625a8dc88ceb12d42d580cd224a425c3c54645856223ea300c77f09e917fe380924c8a9b0e6c268c5c52375132e20985a72375131e20984668807060412b43cd81860c743e3438b817e4b12191c05b01820c76398909306390c861868413063f033416b431d800a0bdc37c81550b7203bc01891f284d30c443528149211e4224134877685731cbc3ff84ed11fd075620183d683770c4472c8e971cad06a600285f300b642b4430880901de040c383812908ca3f2c3944127893602041a38ff080131cbc3e287ff08ca0f3426040058fba001441c814706460c8400488850352224c351882b237900263ee800510e60ba442688971072051c26880090646132c18f8321094a0a348de82b90f8a1f1c3e882bf05221ed4398878508be44f484081190c56099c4378127062a47ec39688690fe23cec32241a9800a20e40d481bb0fba0014439884d112e1f1c3e887310f0a420407e8565111a13d41b3886e83530014439884d112e1f7441c831d06462204399886905f606a4372888d03aa130c3e387d10e621ebc3c29081087a13d407e85e70eaa21ba0eac0051072104c43d41a9800a2204399886905f620e40d481bb905612fa0d4c00510e6213444b912710de0c0439988690fba0ba418e83230f8e1f4439887af0f0a420421e831909ea03f42f38291111a0964166820e8017129c346400590721f7c3518005137a1f7441c87df057612ac25f87c70e62054c07e82bf22ee04643e5879b0d46001418e831f05720a442da89d9001601ec1c581bb11bd002e3ee88390fbe0aec25584bf0f8e1cc40a980fd057e45dc08c919f0571001600281a90fba20e43ef82bb095612fc3e3873102a603f42b2884d0016289c3e88785057e10a424e844b0c3a259479d89c4801700140d487dd10721f7c15d84ab097e1f1c398815301fa159415f9177023210a424e831d063e12e47af8f171df2112c8b7915b0d761b5c7a38f4d0b823d4a002c8390016001415d87de801720e415f87de800b1f7441c84ab097e1f1c398815301fa1f443c29177023215340d485ff0dca180400289a10572090479d829112ea254c18a86f6800b153441c84ab0fba12fc3e3873102a603f42ff86e50fbe) (ReplayFast.packedGroup 6 0x35e4749857117d205e414e8027044a09c2251c309107a0dbc6bc8d81085212e44a480330e5e423c0ae815f056f046405f846d0dae4a3a019c49d05de0bf473f815501fa028422586bb2165004615b86c10d8600445b780330dca071419fc219161d09be372818d0c220ac42c2864b0d3500ce20683b105fa0ba43558b8504322c3c18b81c701b61ff43ab8b37063239643be877f01421dac3b687310f3e42cc0f582db2102078407e822500662dfc4418491164a3b444a4896d16ed00ce0e38317095a18e4137818f0abe0cfc10340118d8600443728033038b0c5c251847d25661b7c2d8864a80671b9401981c50bc223ac25c820f0c9e166c166894d0cea103425a8cbf11a21cbc8408ed101fa153c63e45e18dca00cc31286751986322465f864722761cf42f08c7c8c4b1b940198dc91a723714323913b0e7a340c2f0c7310ad20ac484082cd01fa0e420e2c6e51cd2194431282af08fa2134297869e80231b0c008874b01b625243fe89a3096a071c18b830505fa1aac72c87f501421df485981eb11820b6c84781e102be02fc05e85e110520a02008c3050d860bf4355874b038e036c3fe8e59014242cc16d81eb1182009c0e284b911063e1c35f8011031507164d1840d096a0ec40e38317060a0bf41748e590fea1dcc050877d0efe1e0485982db1182423c3b587310f3e1c0c013815f210202fc07e928f017a166c20b85e307fe25b44c789931336116c66d92671a7d036e0e3831705fa005406d80d5008e42cc46081c5108616fc0cc855e9347372c6e4899b1a71253610c8cb88f27166c46846c3843e17ee1108ba08b3f16942cf84d2856f290c5678ac10cea29f418b894d129e252456485fb152e0adc2b484a3151611f495a87928bf7071c17e8317002a036c06a8047118242cc0e285bf0bf6443211ace690ca21894157848708fa16cc2d8823507aa18347b686c2929b290c33a8a7d062e12d420683b1060a1aac3728acb129e0bf40e3894d152e0adc14d88831516124417283270ee61df408c908f0ed6057c05f89a1a51e166c4158472929b1b945658305129a005454580bf05ca1ad6150914c8bfb0bdc2fe8ed1218a1ad24cec2191869253e10f8a6c8e97088410c8bb68d83088460f45a188fe161442186c10c96179228bc6cf0e1e1d2a27bcc89198e266c58743b38242253c28b41c3876616842ba81c309ed0ade5218ac915962a5c258829b024a18e413882b70ee5266e14d883e933323f418c8303161d26561528bca932734340838dd6932305a40b58776931f374c7688d0a9317087c10e8be8832b0c1c0ca926e8f4f0ec42d387a6931312b495c47e38b5209d2204c3b108121f8a4c1cf890fb5149e5ce85268e2b0bdc38a43699c3e260a038c07106d11cd632087928aff15fc055847b0e6a0ea2035c0a100d5261e149883e93073a54493839701de031c319872a90570d441ff45398c6620aa038c0710a711bee35d86fb108514e629c90f5041525fe1d68533074925f647a86f892f303bc13547dd8be60a84410435b85d6245409b435986b20d6c3ee497789521cbc398873921121f1c40592a91dae13024bacc8f00a2357237bc1cd00490ab615686f6920f241c55149739a360d4c68b496f843e2bb24b6c49d0ae21aec940832d089d15a617c86ad0dca18440c686550b0a15a218fc40b063d253635690a10296253406a80150ddd25ae0e68952858f0b6c850425985aa0b1c12c4969a1260bac35c81710ae20a448fb8a5088a33e8c3188d228117022c07642df88a20b7c4a6487f894e21fa4b2c307060a2da24b1c301060a2cc24b0c413156d25766b38c4d098e35720d4d0ad0ffe423c74a81a9124d256e175868c87c7129c41383e292af444c782820a92ab040c07f83d892a70c4c8a2495180f603b24a7c6f10e1902b606980d5004900d601a86f101592536156804292970b0c75b4949862e12e495986df0cb216cc35581c705fa220c4218f329167087c533488385fa0c5c0e388c71106121400082db0ae202d484286cb013a060430585be91070c5c0e388b323ca421405a8181110523e647c8aae928f3ac456c45218afe14824a2c0bf0fd5002617b800886830d0422649438af60e6a49fcf671d7524de28288c09263104c5af4929894e436c1f14925894e12a45ba4921894e0f8c2d587c50ed61faa468c76b211e05241d883ff06a211a4237842102321de415f815c834314ec0d048c38a8e07f42ea48b194664a3453b47d78a361f5a428cb090b4e2c52025c04b118520fe184883e905f126c41741898a2a06223f5c40b11a117162e885c48c971b94428411182221faa263c4a7098d0bc617282f087df0c1445842358c9608d203bc3ef00ed1c6617b87188ad31b942b4482185d220823b9c3050ee5058e180816280870be4021491d8836366248cc41b1b2d244e1818307060a2c52488c2eb02e1243e17481709217242c6ae840f1a99242e20a840b1a9d241e23d8c4e920b0bec28d86c69203104c55148fb882610646ae48f988f6316a47bc3df19210cce19983310fb923d607783d891df129c58443c18392072c1e040ad8e2e02b2393c727001923ae372838491cb129c2558b42863f0c3418f419183220c62471d1fd1521238614887d88a3314643e8438f8a8e0cbc1c7417b82f6237e86b885489f312a427c46158c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1416082d905fa163c05c90b305ff325c10b8be88583186416c82fd0582001443a80b90b1e42c40b2911f2166179c3728ddb17122b3c17f8d108583186400282d905fa02e42c790b3067e189417482d905fa02e42c790b306b6372c66387fd05810d6e17482d902ca1bb417e80b90b1e42cc1e1875703a6086465c8933191213dc25a829b09ea0d6c3b9877d0efe0464847873102be030c3168cbf1cae054c082864587e247c2316c4b909cb13948b7462585b20bf405c858f216609c230cc61905b200140b286e50d81186630c82d91bd2036c10c8cc68c33001416c81650ce21bb406d874a888b10742228e8489e315b42784609811a1fa2267c2c50f2908ce119810d24e90b6636182d8848b10a426784b9048a227432c860909bd180620e85da8bc3107407645c98426325a2bfc21f1339158e17d92150f65098e17d826321c6158c82d441188221b9a0e7c49f055608b43ea82fb062e186c0e7456f883a0cf4965454f8da237243208d3880ab015400845438dca3c9c0fc860f1e220b1416191190b0605141ea86dd0a5e1a5a293c10507b1146e25b8f2889bf39b4447442f89be160c2c4889d0de6182c21744df893e474c2d788a70c3616cc12244cf8c3221b2235c1010e55073e305846b0b7e416c0e781990a351336258867888d7127c41881cf0acd10fe06180c1197110de18b86e51e4e10dc2e482c5087e16fc0e783d4887f1b943019118886f137c2d9864c80fb01f44ca8d0c88071624453435b99860b046e4433390621b7a147d195051d0bfe3c68ed1191215bc69c42c18e8e26620f4c2cd02d70b5411880bc81e307a418c40478d4a05248448777072e18b40784005800a2d8c0028d63008e370c55c82e9043232bc10f8c6502d634cc160829918050b0625b8dd50b4e36ca023c0050582358c18286ab15720ba417f80db038a34cc6d98dbf0ffa12d4120899b0ee61df46de8119211e1db44a4888302be33f405f804685ff086465742c1800a358c10f8c64808f12e441e82271b760bfc4ab400585822d2400280470582362c199857b1c8a09d2199c2f715510b061b88005008e0b0419981f504d609241ad8b9d1d2208845ec435b8ffe153a199c94f03ea087c1248c73052204dc1ad87ff1dc6310a160c005008e09c417484b7060e086466489330af604dc4e482750ffe202405485a7211e1c1c74a897d02bd09260a4824884e3086453e4047800a441c0238b49155209c45f48403086e12dc35283331a42388c6c088690e5e10fc67486070582204440a88170e0a1d0c74a81191ade0ec420685a70eba0ffc210835108de11ac329847d116d10fe7688e7f108e35e221bc21d18a9100e5a48be91b12152416c83331a420a74319839710261c0c3404333802a02fc72042d993163152160d28d1add09c60238b49192e19d46b741bb866610fa023c0050e9609ac1b881f5220e1b0c17e81c7008e05ac12482911d5a18441108bd90376388c0508c17118242cc2b885850c921a743f385430e41092625b82e9060e1a9416c8dd50efe169c127824882d7005405f908d04e1011e0fa86c3096e0ba418386a5008e1ff40b5878f0491011e35580150a4e02fc06a804700fa42348508d0284d7088452e4249896e0ba418382d91cb21dcc19d877d015203bc84783d902bd05ae174816902d6287c4bd82c10c0107b641c90f71ea1071637281c4813b0bf40e381ed21660c5c35688c7030202742d985b1082e1214343423585de0922115c22d05fa19842b3851b080506863728234821f0c547ed410b8112009203ed12d0542306a035c46f0b1a08ac8714035862a416c8fd81a10dc50046367807c801b042c0878024800b441c00880351b162d244d58d8d155235bc1d88675081a12d464b806b1a420c2417b857b0d4616e44e4808f0ffe202405480a5211e1de4383864702ba057c37c811b024210dc006826b099a089c26780050eed01ae6c5857f18aa15ec00086ad214233a42fe8d79081a0ec417b86a30b72023c3ff880510120cb43bc87030e0e108437c8be901fa01ac079c651089a11242de847d222501ae6c4912d0be615243414035802200d4079806b06e30884572406b806a09c43a586c1096a0ec4883862506e2192c03585e10e7901ae3228317060a057c05f928f0d7601ac6a28299183901ae17c81c70af600044e4875100d51aee182815d0232343c66d857b0c8e1d9468584212575191618282e9063239643be877f0142423c398909305b6057c8408137017e03f4687928f0c8a105a325c2391d5a0c1417483190ee61df43bf8119211e1cc48498ed1026e37646a286671efd0dc618b81c7060a0ba437787fd063239643be877f0142423c849815f026e02fc6f38d45251e081c4cd85b1031e378425c81ff0dbe230431582f909ba343a144c651062e071c1b882890b7e0b1411989368c4b12d418286250fea0a441108021017e057c39e9093026e3072312c77f0bc3424c2a7c1370947088460e42718442302a079c0f30afe17ea079c21f18d100d68838a43159a213c4a78ac1060a15ec09b81d30762103425a87650ffe201c84787a102ba057c1d4928101e6030c0648034802300445a48d8d155235bc33a857f096a325c62a80db05fa34841388d890dca07e413792bd1af233a489d8d8084e30bf435584a319d2220c6c082790c72) (ReplayFast.packedGroup 6 0x46f43e380fd00b6047431d863f0b3a026c3d781ba80ef0ac40a2887500ee0cec21e86a505d20c142558149099611743e287c710ee423c398824f190a095e83f815f04ae420222ec3d7195510f61108bbc86770ac423581458c221b943c88569031a195423e82cd0b0a16840a286990a5e1b6a0b3c4ab10ea323c1eb87c5211e14ac30882b10dca18a40b3917080b300d419880590d7d095e72b810502020f6208bca811c4629c202cc33b087a01640e8846b08ba11c403bc61105f60ac41168ee50cae045c74c825700ee1a72238c2e90956087c6168c27187621dc1eb445d8c220bec21885890b061172235c64d1501016633f8305051a0e743e381b10e62016222ec2b10c0e192434e83d50a661504237811920fe423c3be86710cfe1fd414c821f172110f6182861105621b943148167073a07421fec21f18610e768bb81250ce10cee2558747073a14aa198c96f1605094625f82510f8d00d601a856319310a9e20e809101d9090617c8305095612fc48788e10f8d05f602d897902a500d601a82a7095612fc3e387d121261e140be82f906620c141758e030fb6088412085e7052225a43ec921909290cc635986ef14e61f3c92588ff2396323c64985710bce18045d5855d05771524835417d895612fc3e3909300a61cc435986bb14ca239c175914302fa055402d82a981260c72153cb03162228cc1a48b150d222bb417c82a7160208b429182ab161a0e548e642a785360c04361422b8956423c8448e9120fe057c9548e590676046c1f986d083970bcc8d080a30303054c018846a806b060436e8701095600d418282a9097e450c0be87c702321cc415d8471024a072c49a8cb114fe420472b80a5121e00c41f882210ee20a9a0e5c4bf0f8e1cc430b8221149a243c72b829101420b6c5de8ba90d160c540e5822b23f50aee25584bf043e1f1c3d787310f8a1ed4844817d0232450c18282fb029207441fe867f186e239c08e84e32102395c48782bb187603f401880a5052208b402b83150eaa399c1ec8c3123f6179c1d884230c56159c3ae843d08ba1584353833106b10aa618284ab07860ff423882a90ac708845dc42a9817242c4305861b0ac61aac154822d05560c540be811905b647ec33086888d0f088452642a985521caa238ccc514f62ed4152890e87fb074433f82e9051a450c0be87c7043e048c08e873111ce05548408031078b1404049889885771c84154c7830f460a320e8c21f186500d617d84ab0292326464a8a73051a1f143e387cb0f92423c84487b50e621ebc3f287030c8e481c63f8c9d045a0aac02b83151926108c0e88035191e10645d585490576098c0bc85d5124608ac8fd81191922462c1fe82a8857732546498423108a1a1a131c731079e0f140aa82bb0eb900d624f90b10b1e02e42f38bab087a1524196867b07d618ac244803483a331fc02b8c93062a0aac1168a7305f612ac614874705e6468424f8153014203f43aa8e670bce182c21e832d09da00040e883eb08e2160c131871e8d2f106434b41818dba0604380cc9b04422eea2a0c2ab02661994145854108dd06060c08701095612fc3e387310f8a423c3c08935193232c453f8ccf228641fc8408e5701520f7c47a4781830212ac25f87d10f0a1f1c39887c5211e114c295914320fe088402d87812102395c27a80ef0062024c094872911421b3a3c0c4ab097e1f1484488b115011d1e6478a7303aa30a2380c1810ac614ac10f8221172114ae47b8c9c833b14ac84041818a4612ac0c08c99191629fc1828747121d060629184ab097e1f443c2872b19221e24380852318fe0c248bb81191d5602fc2558c8f14e607546148419192612fc3e5879b0f8e1e7c0c08c8f083e3234204838f014225420c0c091175606747ca8f9b030214c23a8c0b901d91c0629184ab0e02324465d8c8314ee0c1432947018826130c3e887850e0232646458a7f0fea1d1e14c8bb88e03104c26187d10f0a1cac63f83090e011cae1108ba909ea2932390c67109ea19fa380c4ab0826130c3e2908f02be030c0ae87c90e061f2c3f2879b0f8e31fc5398701185242c42f3921b17551c0648d805b0e620bcc8d08153014e0fc438686f3191a151c10e84ed23de17541fe838c8de70dcc048841d0dcf01fc7d646dd96061b661108ad48da300c41ec46c391de243a35dcc9b0e021aea35fcc9b043e30e235dc053185119c63388c7e8d2f04940434691898e2c22274c2f309d11a1e5818c93192a12ac25f91bf1e2919fe10f8a648cf3104c5844671843e309a2f1c4c7192113862708ebe846f178c11b466f86a6410a2f8c46511fe02843f6445188a2208a24aca5f0be2296a0e8c49503a1194e14d890e8c1b0be4306464d899629da325ccd1099632f2316c41912c1189690684f48c3310740424563893e163c2b146178c623e62306c2b10c2e0e6490c86a10d3608c433744df89721efc32785bd09bd147e2f9867f24a21fca27bc6a3057200b47958e58891b126c40d44859ff64a9436c435b862a1944157833382563d0217fc2af02850b66061805b06390b463ac902e85831aac00a90a101aa052a0fdc74b05fd062e242848d06660b42002c2c105b20bf41ad800510ea02e42c790b102ca42cc348860d03de07ec0c5808d028604647a1874b18c62d221adc2c10d9a0b6428f80048583)) (q (ReplayFast.packedGroup 6 0x104c0ab918b024601ec36783730122107438786e6876735840e78d1e86b31f1484784ab02ba04640af87c70e62476c07e91a1014211ec3e487030f961e6c18b82fb054e09e41bf81cf1a36104c1ac807a86ff3464155875523f6179c31588d517c10d6604880bf0bc101ee08c80fd05f601ec68c822d0556167203dc11901fa073c68b89730a8e0e241c6843b00f6467c34142a78f8a423c255815d02be016c05f87c70e62476c08091a1014e028423d81f51ac226941ec81cb082603841538d5284a31f1c398847b085e041610e8be081c31f1c39891a1014e476c08080a301c208741d9409784a20dfc57a8af114622bf404b8aff09520c1c2a692cd1095025e57e856914620bdc0a3885f0bfe1a3457d8af32106104c3e287c707361dac3da8731212615e42b9815302aa18a407e8105020210e42f686150e922bdc04b8359015e117c38b83f10dfa1694202437f84a2195434c825105521a6417b837f095609440fa8c5b11e631444bb84712586055408281010c7d0dfe128837f0cab29a4317c22114950dfe34c825106fe0aa618282f70d4612ac0a484bf228645dc3e3805b0e62093c154815486ff1a6417b84ab0292094425f87c50f8e1ed4398909302a6055485786b901fa00c427e862f11e6314430a8573023a04042f6843918a631043a4837f012e195234cc25118b21a6463c84cb18d51a661288c59060a29bc4ee84ab0d4e1a6463a46a7895612fc8bb87c50f8e0464847873106fe054c62380fd0c8e1854637469982e219fe1528ba484a3094433f821f098e2d0a33fc2510cfd13b63e38731212613b435c469194560fde352824e82af055c1fb845e84a3094434840e18f8e1cc43e587e50f36151c1c684ed01c11a4610f868b843a2fb230ac2b10c0e193c3df85b30b6216fc30a8e890d39094625582508d13087c51c467f843e2d32338c11708cd19866c983df1ae5195e2638d6a8cab313c08c835908bd1936303864f0f7e22bc2df43fd895612fc3e381490d460bdc2ff824f07f918fe1ef8e9507b2249a31dc0bf1c0918be6288a692496315a314d1cb240a28c2228c5e70ff5080669384510401189e184917a8c3704943b945e9845a39542f4800c807716fc18b86ad0076214c1054601895624922f4c14d12d5178e23e844a835b3f0c0d690168bb7143c8c945d191f235a22dbc28d084647022d0cb97172a292c27a8ba280f304f403c800c8b3b39e40a141f18532260a0b5c6ad062e231c17c80b902d60b6c013416b85f2071c05c80b30a6607c4460816b004915a62538af2879b03241e6447185ee11c2285c3df1a35045608a85a7168514268418d1a89af1cf43a18731102e476c551928d155d066e4bf83ad0aae142c28485da811710740454079833601e2059c1cd01a60ef4059809e89ab1074894416b81aa05aa101c4a50e89005e116831305f639cc4a98199040616dc00b84870fad100e26a84d70805159e56f894715d5158e03480ec831b1b940c642cb859638fa0dec1bd1c71158637b8e6a8aa306648d545419c26383c8de4533838e0be4727452788363562264c17d02b912562559125081e1c2a238c97702a5042e046810a88d72e3c4698b5a88bb2e3c46c8b72887b2e2c5c792d1167510962d588be87fb0bdc2558eab22ee12fc86d817c87e744946b943c585ce353a1cec0cd1ae50cee455869c86631064498431b8afa0bd43f142298bd21094317822909910a5618684ab22ee3aac25f805b01821f1c8498294855b157482042958f0e0c72130c26104cf086404d42618376098404d4265815204140a842618642090212bc3211545090610b8be283a32d04472868c8377026c10c809b0303085c56d41678826106c5a941458432084c578411788262d0a04dc03518f600d41108ba680c30ba418284ab097e045c8a1817122ee1f1c06480c305361cc40c0815480b3172c2e88274806b016401a8061028a059c04d824108d5069643b89150c4d026e0a2803500b2018458a84a90562026c519416796064b0464e8a73259a4aa417c82b10fb21cf43e3892709820fcc6484145806a016403086dd028a06ec0b381a4837712ac1bf81190edd06961108ba882cf0c14255816722f629ec14a81631769059e3278261060a12ac8bb89110232099c132846f034a403a0a2c6dd14e6246c17c81d3028a3254146811d0f8e0ab463f414594e6246c0e9852318fe047618484ab097e45dc75587c702421cc418e809308c9026e17c88dd097d0186198803500b2018429584ab08d64b3410f8c3b0fee1532030c1d700c2047418283fd013607441ce919706fd026e08e852305d612ac10f868d11ce2994613809b210630ba08ec5e3185101863488aec80b300d402c80610e01045e18284ab0f8a1f1c847873104ad026e18284ab0f8a1f1c847873120fe057c8408e5700b6046c08283c480ef2264280406185f20ac43088875028a1b74030811307321eec24e80570ec208c42a880910b6a1a7408c92a70c56391c8af8bbc80c30ac40a288750dba12ac0b38077013610f408b81b101fa4204397873121121f1c03092a8822f12ac265811707ae0a3465641178d4a0ba418284ab02921f143e38877211e1cc41278c85190e41fc0af90811cae0474293409b860a12ac0a4883514f229ec5408a75022e108c14686a50362450c8bb831b022a) (ReplayFast.packedGroup 6 0x5a40e7907f040208441468a6a84230c14255817d239101be03d801702261aac24e82fb0c3a1eec749806f0dd904a620d8413156501be18b844d08960fb42898487092610ac037825d0b7e1b8c273827f0b2a084405987a901aa196a01dc4ab097e005c03d812900ae0aac189803b0f8e424c029868a80771bbc0898b9718ae00ec2a48e2920d506365488627154d04a600b807b02f212ac25f87c5211e04a45488647154d04a63e387310f8a423c255843304720bcc0aa8153014e028c0948309043a2f4a094c15f02ba016c07781090e461bc44b38125134901ee11c801702261e240c68129043e01ea106c17d0869080608987310e721dfc40591991c060a44228407ba2fa12ac0b4907f035e073c2558305085210cc346908300f61df43bf90930e62380c0be85e7235e2ada0e7c7d10f0a01ea0d7c221174906361178113045a0aac1898e550266219c46287fb0286197430f80e5011a037c16783d5004a08342b6809e8253005c3c484ab022610cc0c6812905ea014c3ff88090e0e1e8c11c84ab0982423c48081af036305f40ae41af861214220bed08f0d4605240af899102f904a62148aad1b1e34940948bed03aa1524260829d1ace1f248d78703070106366208a6918b223cc08e411b8f8e046c84980531b0a049469241799882189c6294169a11e1df43368a6f18ea13d46234129955a149c74381d512b9046e25587c50f8e423c849907f02ba0c246928a910f0e310208ac3011675025e3138d2680ff3104626869718a5018e42d8d8e802f005c031806995e2011e1108ad28077315c62d8c530622185a00bc0630caa12ac04b84bf0f8a1f1c8478731002e0ac430881b10076450c83f9081017e046407e839104b20b3410682070a7601a40a1403b812e005c0c6806318b60f7c6274017895612fc3e887850f8e1cc4031809705f6005c1749143210223f405f80fd0522011c03f822d1caa1d548dc8e670c1600ea03fc7d10f0a018c03dc2210b41011e17484ab097e1f443c288fd05221f1c39890811cae00c48a180930f8a423c83f80ef01fa046402d830503ea08e403f804708a6080403d404782521ca43678169122e011c486407f85d21f443c284f510ee31da03dcc4911e218fa00bc063095612fc3e2801718ae480411682ab0626317462d4017895612fc3e487030f8e0524031809705f61aac18b8c5118ae01ec62982790846310411681cf055617a43aa8c4d1cce179c5cb85b70a92098c33d81790c56005c143407b80c6314447984ab097e1f2438187cb0fca1f1c39887c5211e1e8c04b8523097210bc6208c4d061208a420c826502be45dc02d811b00f60a445cb854924361a042fa862b0c6e444c627859b0186175437a85750e5901ee04b842f00c6313420c852318820c248bb84ab097e1f14847815f0f8e1cc462887c90e061f2c3cd879f03ea01ec315811b00b6099447981151896024462780c30d9e1c3c3af807f1f420a7411141158a8e0e3c1978681053a145c1da80a507a501ee03184ab097e1f1404b842f189a106425c91130f26313a031c07b0d12087c031807b012e06c4596818d0229047e1158b40822b2d3c185811480c7087c03d809700c6047c5a784a9097e1f143e387b50e6211ec5a28b4b09520c4c155822d05f61bb45a086c9093e160c4828199050a06bc08c929b168d047e04b807b00c62d3c5a592d11659018e0a38b45169608ac5a0842f168e080c14687c50f8e1cc48d081171686029c0518063039e2cb2031c7b5084621c431c913d08c2018c1a9811f167e1b3c20e80910e1e01fc7d88e0b1f661b5c4c483f51f5d08ae20c8338840308b4189875504e6154414241b185620bec35585e903610386255887709820c14115816904d101ee10f80e100f62abc1ef8aa281c301ec070820084630f7c6b54201895607d425f87c50f8e423c39891a123b6029c6bf899f1d2a072e077863e820321bc34e40e1812e01ec07082b105e612ac25f87c70e6246848ed80a701fa04041c881b1046212ac25f87c5211e1f1c0a481f503961a94188824f0c7d072e25584bf0f8e1cc43e2908f0c220ac417d85d11a4e100c21883090c8e160c8bb8d8707aa192408c833a81c312ac25f87c70e62476c08091a1014e1f14847807b03ea03846c889b30c7d038625584bf0f8a01ec04b82fb01c2072c100822d05560c4c62e8251843a2fba0e5c4ab097e1f1484783090c8e0a9a070c4ab097e1f1c39891db01fa1f2438181f508a603840e583111a4e219c3aa8bef0c56179c46a41cb895612fc3e3873105e60524755917700b6072c1fb89c081c312ac25f87c70e62476c08091a10146029c3e290890612491475591771382174402d83f107b21c3420980e10de6356a03dc21f00f6055e10e8a5280f7087c04b807b02ad063618b86e5056218443c88437031a11f437091a70d41055e25584bf0f8e1cc423d8d5f085e073c6bb86271a3901ee18b84ab012e01ec37282b10c221e4421b818d0f8611f447d86e1098216fc3e385150e6213a412d407b895612fc3e387310f8a423c04b825100f6461c6c181cf0c8e348a03dc7c70e62476c08080fd2342028c053847b0f921c0c3e5879b0f8a1ed418b84ab02920bec1ac82bf06120ecc21191bd00f60dfc08c918b02ae357203dc149057e12ac18483b3084646f40e789671a36))) (q (q (ReplayFast.packedGroup 6 0xf4c1da8c9084a332640ecc3211ae104161b18157020a01fc08481a1993a0c846ba4105895612fc19b82f280ff0764128815706c612ac25f87c70e62042403b8017020a313461e84190e4a39fc62c80fd093a06848c3807f06ce314c13184ab097e1f1c3988017187a1fc40528e7f01fe040c20c88f30f921c0c3e587e503ea088e1d987330dea1d8c111822b8a920a8c34086830c6a167c26985750ba901fe00b8c3d189a12ac25f87c90e061f1c398807f11c610a425c8297010e112c08c837a8343177c0d0807e820b08ac082437b86f611b21f6c5df034235843238d1883b309440ab8363095612fc3e487030f961e6c3e390930e62042403b801703b223cc61e87f11cfe028407e817918b242b408e8c5704ca31020bcc8331896313c2098017187a126c18b8543048a315c0bc8c530a8e0d4c1c4832d172e0a8c2d686830c56179c7479179089e16242df871083b309440ab8363095612fc3e390930ece1cc40848077002e476c8d0805301fa0ee4676811b1b0a10a41b382cf235e34946c785e703b1046e25584bf0f8e1cc48ed909300a6005c1dc8ced1ae603f48d080a110660f4c229811b076a0996059865104f202341a3826502210ee625584bf0f8e1cc48ed80fd2342028441983d3048a0bec1dc821d17cd0f7625584bf0f8e1cc48ed80ff2342028c05387c90e061f2c3f28309010e0a5c16b805b11721a0439986f50bee17ac31b859f0e5a15dc2ea43d38836104c6a743b9895612fc3e3873123b6150c07e91a1014220cc1da821d17c50ed625584bf0f8e1cc48ed80ff2342028c05387cb0f360ed41d983b9043a2f7a1dcc3530a8e0e3410e88b500210ed610e8bea87670324091918a85e71f148478e950f8e1cc417991db2342029c1d9425182120d8c1288156876703bc1c84251895612fc3e387310f8a07d400b82f504a20bbc3f88e7f020603fc1c88c5a84a3005c17a84ab097e1f1c39887c503ea0bcc8ed91a1006203fc1288391a11e05243528311132218fa1c7d089211e183c2b28111235e10b40128089025e0e040e786471b0d04be157812f02850e062858d2685eb0bd467141578212055a1b1c10915e2087456d425d8122107419e83a50d5a10a425c8e87047e0d8c086814d829a09721bfc21918760f7c617436d8ca209e21acc3d721063182167c42909bd08fe048833d083a3a1c1d283630aa905c610c8b1082130db403b8047095612fc3e38731060a45dc08c91430866005c10f83590212106417282cf02e2420472b8291047e03f405085b5083e3fec8e880ec86db01dc02383c308660d6625584bf0f8e1cc418291772286087c08482cf0442420472b81030126140438b889b07e1042602d8017116623b48408e57006203bc08480930e4d0c2e0508832808f087c02342a787e6326a08fc7df192901de08f8077054d01ae25582ed1da23d2c3978731211e42243e390831ada35c46488d73061a140c0ae8d75023201aa153c017054e0c2c6498339864235aa185c4ab097e1f1c398801703623b44176c09b0642338a0d8c25714e5047e0d88077002e047c25584bf0f8e1cc41768aa506163142176c077002e06c408f84ab097e1f1c398833902af055c53441d985da0a5c0ec824686730c2c19c42f587be33ba143c889114a353a0d8c0770362314410e8be4836301dc00b82a7095612fc3e3873103623b4461e84ab097e1f1c3988ed105f506c603b8a3904e629a455284ab097e1f1c84981b10f921c0c3988017150a10dc4808aab050e222420e82d394d20bd454242878a8e17e41518a5284e709cc1ee8aa284530ba4113822884ff0a4c30d407784fe01dc14382d3043e0d642558ed10e621f1c11083d717350b4e00b82d2850f0884143407780ee09fa1acc221173d01de00b807705a7087c1108b9280d71b9432788eb1e4e083c8d182c300d509fe13f803b05a63b4439887c7043e420c579433b8616314419cced118790c2e23d91db1abe041c670411f9472047c57842fb843a2f0217ac59914a50a9e58c82a70e621f1c4728117097901de18284ab07860b3c8a184bf22ee1f1c02d87312102395c768810301fe024c10f890300ed0b4e10f8af4859f0c1425582e502e20ae614f828684ff005c13f417798a22f940bb8484854f28e47688b44850f087c5254285950e49c4547427f843e2bba13cc2af22620c4c199802484e72abc551928d147109a61a1844d04cb49040274263920e357212ec49b09320ef4246425b852e18e42d64259991e3244055852084530a4c27b42119da21cc43e384750771083614982a11531080671e87fe83af104c63341cf86160db440185a71ad906c60298aac802f08e400b82608077087c5184017802e075c01d405784422ba201dc1b100ae00ec02341b1843e015e01d801715e228e41798057169a0b4c5a081b1168e13b414641b189362d3421488e50e2a44e202bca391696015c3c48b2d168e18e4146811f0f92165c38191490b5a2cfa01dc01703ae00ea0d7c7ff1012423c38381b082d31cc40be407b9b0a189c692406fa11e0ae201dc01700f600ec03780570556087c317917d060a12ac11c8113086605a43fd85e7035e42bc100820d0ffd06be1468c6e82d345f43e287c70fa2423c398878520fe08448cc867f18e901be01d821f007608e400b806f22fa01ec2558433035e) (ReplayFast.packedGroup 6 0x49a009c00f002500de1828036859302d4299418b8592062a1bcc4ab0a350dae25584cc86b3026c63e435783a6005a11bc23904c103e607c8236806b08e401a433b8a6e2212093c48109dd004e0098126861712cc29442818d5e0a020d4ceb503510c06279839085f7024419e823f074a1dec1d6419b883a0cf40cd4153948e2dcc452815285a711ac589425b883612943fc825a857f02b403942b9a176140a134c42510a109965a88b5d11762c12131ccf1013622ec67d42599ece4722128c5110c45025e04b8d86848b12942eb423386062c4a0ebc3cf1a0d075668a827f1a9505e65b3840b16e505de3e5879b0f8a1ed489e8909071102ae20d84c28147339c3138cd280ef35f41088d8e80d7364c6bf8f4b19dd019e6bf82111b210156677805386223aaa023cb19168a3d2c5a6403b89560b5c260830d0f8e1cc40a2403786220c3464e4017808e051c01d8053017e005c4728055006e23ec16b84c1231e0afc18883090f8a1f1c1ab876b0e62098c19d806b08f6019c4ae406b989a31041d888a306ce1d7422b8c5280cf005c01d8047006e015402980bf11f60b5c15a88e509821f1c398815500ce0cec0a980fd0142098c3cf87c5211e0c441ab830d0612096423d80d301aa0fb468c812b06ce00946b0808d04d20ed2033cce1015630f201bc03700ce015401d88e5008e014c05f80170146029c035811b05ae130403b8309061a1f1c62c8c411852424c856812b01a6035462b80810aaa099208dc40707a6104c1804077807600dc02380170146029c035806700aa239402980bf05ae119c18480771a4a0d9c08d8d84814f3b447a58731005e35ca051cc3d19c6131c676406b9afa195c628403780ce0154023803b00a6005c01b840707a6104c048806b1ad60cf41d283ad04ba1dea035cce304223b446b88731086e1f1c146806a806f127c0338055007623940238053017e005c16b84c1056a1f1c398815502a6028407e80a7083a20cc05180371879028e20e8ed102ed00de0238053017e0b5c15a803b11ca13043e3873102aa028c0a98031231e03bc05087c50ed6046418482bf002e25046718ce519a600dc3318ce6806f051c00b83b313121bd41d7874f07ca0cb41f085b71ff6087401b414581363b4464940a780aa011c02980bf05ae0ad401d88e509821f1c398815301fa055405087c90e061f2c3cd830d00ce005c0538c3d18523b440bc8c50814f0154023803b00ce005c053854305f60ee412840a780aa011c02980bf05ae0ad401d88e509821f1c39881550142019c00b8889014e3b440718176814f13043e2876b017e463c08c82d706120bb46718cd301aa038c3318ce319ce0dac082406780aa019c01d88e5008e014c05f801705ea19847a580a7080e0f4c20980851ad5029e23382d70622316a033c055008e00ec02980bf002e0bd403383d30826313c6ba89270e7a135c39880fd020e46841858d6a80cf015401d88e5008e014c05f801705ae13048c7831106120c343e287c70232316c6938c9d0e62034c06a91a1111a15540508233071e20cc01286ed011a0d1c1a780bf05ae0c446ad830d193a03541b580e306f1015601d88e5008e014c05f8017163221c45788117168619c40ea84c1169a2d043e287c70f9642243b587b50e621e6c44a91a123b6028405380a301fa03fc0a2883316062cfc06980d500ce2d3c2a1824516962d1c2a383530f4a0e3423c821d00aa117a033c5a71d6210445968b47025610a4246404780a600ec51c804700ce2a8420c84ab029202fc55183b107ae0b5c8c787c5057e0c243b587791522228c3f584570b36232c5534067954202fc55783110f4e2a8a023c03b00a6005c48080e305a500ee01d8053017e011c03384ab060a057c84787c5043e0d62033c21f00ce0c1425580bf02be423c3be873d04ce14fc89582b903ae086461b42b9843230e20ebc067095602fc182815f0e7a1cc48b082671da2075c2a1837e80cf12ac05f830502be1cf4398908101fa423c3be87f50522019c8b080d3043e1cc472b80a1210203f42038305002e0ae429f8ed1064e44ac0eb849b1fe60d1c012842d0256112c623860f18890ae62098c3e825704ac119403b807612ac02980bf060a057c847877d002e22cc17282b911f90fce048856e87bb1eb442a4301810a35ca114c30104510f3e18f809a878b359c18f8c9a86f70dec6468d57224a1cec35b437b89561254207832919310d8e6b98c9b092a35621abc5d11ad224a46ba42d5878a32320fecc9d1ab612546ba4157a2c207f48dd4139957a2afc1a48aba82132c7442a8b1e820b103c33740fb963e2db41938879166501fe8408e5701fa02840768089011a04e40128233085a03ec16682d51cd5014e029807f06c604240ab8105189a30a433a8c4e85e7230c2a383cf0712116c1ab84d30cf5041625581d50426323a03bc2131935014e1e1807f06c604240ab8053095612fc3e38731002e23cc61e8c290fe239fc18680311d5645dc060864480a70d8c2558157097e1f1c398807700fe042400b91db234203f40508833020a12ac25f87c72126014c17682510a86326c1908d7284a312ac25f87c70e62476c07e87c90e061f14847849b04a20bcc08f842906ce112c2f3837b061a0c848bb8d4f1a36151c45c437b87a6246c6468c7f1922151c1ee42f38426)) (q (ReplayFast.packedGroup 6 0x2c0c4388b190422106c2a38b4509860d9c3e287c70f962d0c5a3876b0e621e6c2d583530fe239fc10b838f071a00c407f80c5019600420abc2670836130c3e8878522560c0c36c40c9895612fc3e39093215a0d8a031c7d10f0a1f1c84990ad046644aa022c063008a168c6ad404580c601146ab84cb1b41011603180170192071c088815707be0114124816f058e14e46a74249849214e4319890b222909261ef8d2908320c440cf86331a55011600b8157038e03d41898b9d1be607a43be8199032e10640a5921f0492011415a8311225624fc29342499a9a3d8c6784157967e132c5a940c980c603246ad82191951032603180c9194a08646ab40c980c643343768111002e032430b823702ae0594124898d19be06a46ac4249869208646534157846e098c0ab84f30432242a0abcc8d193e0a8412440c98dda018c00b826502ca0a12031c0c900c63644061c2211845018e37680c9002e030c08883570836151c12c84c30f921f44381878500c6055c27a8087117227042f38257023a364a12bc1c705fa05bc1d38d690d8e12746bf832f0559055e693822117b9018e08880c3002e032420d825909861f443c287c721261cc43e285470dda03d41ab81570aba018c7b88257214233ba12ccb4f0437088457541e989520f6a0e5c4a904b103262548017018607d408880c9083613043e287c70fa2423c84487310f0a06949468b9d03963a443fa9089002e2e7443541cb9d2a348c4c08e57210200c40e541a59696132c5b840c98952005c0618111083613e425e87c50f8e1f4484490930f0a069403180c906222e7494683fd1a7903260648016834b1bb400b81c702de107c82e4157838e05bc180404b893a112c02584468187055c1b48157018604440d28c9d1b26270414a8b4e834b099c48982a1034a243c25582d282af030c08881e902ae234c64c415785e2099c20d815683d312a408884bf0f8a07a404d821b05c507a625484bf0fa21e143e390931ec642b428e8c9a8187030c0f483699b22086466741e9802e1bb40b280c306fe0bf408884c30f961f443f2878503d232745a7803705ae230c2b890e3093a019c1304301883e157483040c3802e1bb40b2811101860cdc18084f301350c0625484c10f8e1cc43e282ef05e21fc473f803101fe0c0219bc41512310bc60b88b4a818712a408884bf0f8a1f1c39882e3006e45dc75580c3066e026a061d089072e4aa484784a90d4a051c17782110fe239fc4c88093006203fc1b480c307b10b8e25484bf0fa21e1417181e983d20982171c33716050b1e69883491a2d0ad666f834919f10a1659f834916b5055e254815709821eb466640e1802e071c0fa81111ece2e741618eb71b1e352417480e084e72e2c4978b2684af395c27a82a90142352c1638d14841b2e3c4978b2a819303245a6892f16310326271923106922e0c3158b2910ce10f2061c3f90192030c3bc86ff08b217642134063822242b40318d93110e2e3a031c0171ec6018c5ce8b4c83ef35a42048d7e83d3244c89540639ec6018a0d8c9751ad10696895909d0d6d064618786a503ed063615580428273105425e832f07a104a64548321115904460948a39032204e40c68aad05e206c42558725154202cc55190830f8a1f1c84790930d6e4a448578aab154a179c0988111154e191c1b68a90831b04e40c88239025228e400b81b105fa12ac0e3831701b605bc0c68491154624045488aa112920ec442a83090f8a0b5c043876b017e04644d04191825228e42558017150a04e40c88aa108320f5c3e3879f034a2ab4346857b056a0b5c05f823705f2071c94780011546105c1d480a1118106960c88aa1150a005c04e809b0cea2a8a0c8ca85002e05ac12b809a827309cc094c139034a08340c884ab05ca005c094862d22c2130405f82210fa21e1447e83270522008454d8725152504a600b8305095602e40f48407082604a456180910cda20320f4c01709560b948b084c1017e08843e8878511fa0c9c148802114a1064600b81e90322083610c868683230c1425582e5038e071406d816f041a18b40c841e9850a07a410c8a76850b005c0e3816f095618b48b084c1017e1f4400a8785064e2a542658a9c834b04e40d28219146507a626582191501069600b82e50472069452381e9149228fc25390830d1a1f1c3e88a3d21261e1405986b705c6380c1938a450bce28dc088836c834b071c0b78a3d03d2292406d8a3f07c628da09cc3a5050a04e425583d70f8e424c09b822114c104e609c8221149d016617584ab00b213443cc4139850a0e941338017076a0ee400b81c705f204e405c82db03d600a44a981a4876b005c1da83b982d60f3a1dac01705be0be40d2c4ab076a2b0c5628a9505d606921dac41309962b4455f82eb0f3202e4860428584ce0e9418284ab07720f5c3e2908f02ba04643b590890832458405f801705fa071c00a83b51506191c5448285151a49145478317251e25242488a870b3611cc1d8882a850b005c84481c505090ed600b809d07c20f7c1da43e18442298a1dcc01707720f3e1108a5687730bf405c858f2166099a1dac22114b10e961108a2e83d3132c51f409d8d5a0c5c16488c7013a02b42b8858b03d2000484f41318d5a12e42148667025a04c40a6c14d09190e3e256841086ff106448e41278912) (q (ReplayFast.packedGroup 6 0x2441b98111002e08440d4815704322d1c5a1811710e223945a284b904ba0d9c2d590831682018c59687c50f8e24841d882fd052e1dac39880cb018a0ffc3f88e7f042e0d4405080a901fe49a40f9808302760cec7d241a982220844177803700220244252828d0f8a1f1c3b587310fe239fc05080fd0dba06a45a1811710e22d142d58833168224841d880cb07fe08ac7df8fb90a821b5c22a8fbc82af08445818b09019248cc0ab4235897a1c2411a41a986060912031c063169a2d0c5a088df2159018e18180630fba2dcc42a8b6681932c341b38b0a806f098401b809b046e086417a403784c200dc13181a104c200dc064826302221bb400b803703520594134c8fb0a5a16a429542638222004404880448193098401b811104c60322130c1bb04d209840888913050909a6130811104d20a165818b4f169a0ae4856426984c204443ee845d0c95098e177824484c309844898b4f061e2c0a130c6ed002e059413092c111f613043e29089169e1b4c2d48b0284c344ac3be878321121e8c130908316e9098625482690da508ce64e8d69063e35d20d4c23305ce265c0d48d728467246c0d48c9a819300dc30b8eab193a03346ba40458542207201fcb2906922caa008c111002e0114008803f01922d646d08737046636c417b90830d1a365c0b58cf70f5a355a119c017007e00440648b59008a0c5c0e382fd01b602740b78d2f003e0c2404382d70232098c6d440c9802200fc0228261019105c675b802e819308cc00b8111019205c46ac8d4f19be420c17c871282e304441ab82a904422fe2064c233022203246ac8d4f113e42b2064c11104220bbc00b8317038e0c141508171019218ec40e4261808a004401f82330956005c0e3811105fa036c04e816f074e007c26087c70fa21cc43c28bf50fea0a1c66f8d171cfe189c07e834f1aa508ce00b811116a6420c3e387d121261e141198b5b215a3adc17c8b1a8467036c59784f5167d05c625583050d6900fe008803f02e232941908da082e300fc0888011050a098411981711ab10a1601f8011050a026c13382b4850b044401f8011050a0ab415ac3211a9d0ab601f830d022208441778017095600440228887054209143c18773229a1e8c08c80cd0982367425c8d9b09ca007a142c2ef0956247c6468305110e0a843bf87830ee639648a687310f4639fc841895482d305a43bf417186f6353a064c3a1048a369c1b38daa807f004459f821916090046088803f01921cdc1ab817100220a1420d84c10f8a1f1c8478264850b02ac6b889b31b1e348c20d9083010e0f3416b4011819200fc0b880ab0222005c00880450e6e0c5c0e3809d02de0cdc20f84bf05ae1f1c05f8731251e081c2d985630142395c3f88cea82e3044401f801700220114064873701ea0d5c06d86ef224e01c40b8841b09821f143e3908f04ca063467542658e6241fc72b91610442016c0498c2111ae0c720b8c55d0dde106c26082651ae22fac6c1854b02e109963d68221184102ae18483051a4500fe0228017002203245b8840f0e6e044426087c7007e2c9c04e8272807f011400880c9002e1cdc0888b71081e13043e887851696008c1938b791672036c05583670dde157401f835300e2414208ecced1282047466940c981921bbc2ae854720d505c61a990508193011400880c9022212ac25f87d10f0a0c5c00b81c705fa036c04e841b02e2096418484f5010e3aac051811904c702fc4a48491251e081c87a847284b3334c1108bbe82e3005c17e81c702de107c20d8111095612fc3e587e50f8e1cc43f880a1216607ac2b885470baa166c2af911120a5032600b8011022205c406486ef04b2106c12d84c30f8e1f4475b878505f22c6427a8b1684b72d343128b3a84b303d42ae803f1ee2428412bcb190493088456b40c98022011400b809d019105c60228111047203240b881c3094217cc5a188371665070e1778b4d16e62cec15087b682e31bbc08891270406106c25e87c7212642b402b8b4c8193011400b8011038e036c0b7841b083e151c2ae82b322924082008c1710022070c0648c988387099c0b88305022212ac008890f053e08645dc417180222d2c0088170819312546b840ab97020d9c5bc4011846e044400880ab0466032404d8941052a33b2064c0c9022102ae05587c72126070c58c90ad1699070e0318266802304440e1823305da044400881c30466011420d8547042212ac25f87c90e06095c24a830d1a3635ac8bb8627052e04646b682490d01095e25584bf0f921c0c3e387310f8a423c63f8881028a189c0438681023e0464124c62b097245ba0e1c011002e0bf408880ab0f8e1f243e887310e061e140ab8b19112a2cb42a3829704b61a0c5a385e7085242c4025415789ea08645804011808a055c12482ed0222106c25584bf0f8e1cc473f87f1006208443e487030f961f943cd87c5211e0d5c0088495061a265c6b58eab22ee0d9c04980c707e2047c3998717015e070c1794011895612fc3e387311cfe03fc3f8803101421f2438187cb0f361f143b5908f002e246c64881450a8e0d9c08f835307660e241c6832d0456323c2c790b121a2179c1d7879d0802024c008422b81fe00c43e487030f961f94052873304560042124c111046712ac25f87d10f0a0ba447e82a104cd055e022811102ae) (ReplayFast.packedGroup 6 0x35a202ac00b007e00bc02383810612005c00880910c66141c0cf80bf080e1d4447d40478222002c0088091060a207414d82a517b601645ee403f805e04440058017006e071c00880910626019401f8047033623ec25584c103d21f1c67790b91b25011e0e5806a80870c4c0e380910256075c102403f860a011440e82a517a20d245e7402f8016005c01b81c705fa05bc0178317013a036c01f88fb0086334c0518309010e12e44a48491056e0b5a021c111001612ac01b8017005e071c0b7803f11f613043e587e50f8e1e7c3b387310f8a1db406d809d062e0bf417782110fe239fc05080fd05b607ac859802702ea15c411280f900860c2414b92a105ae02fc94782070b36063c33985d48087346c68c8d1d250212741968448807f005c01b802f01b6004404e800b022202441828045103a0a94036402f802e00dc0e3816f007e011c02186ed1c96002c2558011005e23ec26087c521120e043138087248a361c08c8bef0a620aea017c047001600440488111060a2074017829b054a2f72017c111002202440058037060a207414d8047005e07d430b83df12e2018469b40438222002c00880910085011e01f800b002e00dc1608015017e450c02a402f807e005c17e8111001600dc0088091093a149437690e30b0a18f4017804385ea0c1440e829b054a2efa01fc111001600440488211008a00fc1188066807f04440088091002e00dc0058045038e05bc17e849d0dda438c36385850bce18f401782ef095623ec26087c70e621d9c0aa80a103d605d49508380805f071c0488313002a066487e80e30a1a0822005c017006e04440058b71007e010c11c8273005d010e005803f17161cdc0888b4b05d200445938f4b16f218643468b64807f002c00b8037007e2dc45a5809d01b62c9c8418827167100fe0058b8d034a002e00b80370222002c01f8b19008e2d3417b804302d60742021c017006e00fc0238b4d00162c6417c8011012204445a78043165a491475b881080870aac56d81b30085011e00b8037001600fc58c809d05824b045a792cf165900fe0058017006e04441748047021200fc04182f902d601940b984f50efe3adc0bc825a82e72cd459d8b3302f62cc201fc1090222002c00b8037007e0be40b9806585f2071c15580430052019438d41098222002c00b8037038e05bc0c580db013a042428c8b16831704440058017006e03a41f786010ca604ee59e84cb166503a61608248808f002c00b8037038e00440488111008e062c3568317027606ec1648113118e02b4947820700e6437c0a1850d01d2092c8f241bb96522c5c30c84f52242042209dc18b0222005c1b3813b16462ca414687c70e62424c7e29081239606a639f86848317044400b803f05f204ec0b9c17309ea2cf41a48b3a82e71df43bf90891d6e08349228b3a82770b2409582ab015a1c6c02140478016005c01b81c702de011c04e81bb0211011e37687bb10b22caa005c1110472002c09d804700162d0c088813b169a42b440487a30022186442a8b408277002c11c8017006e071c08882fd02de2d0409d80db11f623945968297044e08d45a2849d02e60f5c3e387310066124c784802682e7036c18b82fd038e062c87186c7004e0a042c581730906157a09dc00b022204ec1088b448277005c01b800b169e4b040e3816f16820bf40088091093a1bb4871858b0b0a18f41eb87c521124914596831303322b6c10488010379002e08882a1042206a409d86ef03b2002c5bd882d1669002e0d4813b0dde076408880110016070c10bc0910335002e00581a902761bbc0ec82a1047210641599022801706a409d86ef03b20444008841d0016070e4b187dd16cd002e01b81a902761bbc0ec8317002e044417781c701c6081c0c781c309721b7c31584dd1666002c59d41c385de080c34681c283ff445c2d881fe83b3449c02b882504422b8a09dc1a902220844008809103b2066c09d420581da081c0cb850482771804198813b098225940ab8b6683b32df41a48b7a83af035406980910aaa04ac0568343259611341d6813304a60b742c641a9802e00dc0e3816f0352036c19881d710fe258c43141d7806e005c08880db042206ec146885516da2ccc5b5894908520c9c3ad8032837700dc00b80db02221f443c284f504422b620d4c017006e071c0b7813b16be05862658b68827718041eb87d10f0a3d8c10d4037827600dc0b0821903b10586088813b006e00440488cbb19320c1484187c50f8e423c39883931039055e17787c70d261f4209dc03705e103fe0eb8d0080c7189c1fe8cdc806f018c01b823705da00dc1334083963e2ca443e8b2080c706ec01bc06301fe004401b81110422024402283390276020c0ab841d04ba02146c24157895602a447d83288277005c09d80b9088904ee0888091008a0c3447d82d7019a090207fc01100c6044410884ab0122011407f8c9b19261c9430c8c8e81ff005c17e8011006e018c088821105de08e40488357008a324448d8c93210612743e387310ece1fc473f80a101fa0b6c4198c8f01963254214836702c2112c63f88810782179c92b82468197420c3e387310fe2029473f80ff02061f2438187cb0fca104c11140c58ffe2024847870702be08143f840a9878a35ca041c30d104a0e747554045860a0112031c0370022))))) (q (q (q (ReplayFast.packedGroup 6 0x13541f3897f0c0a0f1a000c111002e00440e38001022e239401780b902de2d34260839b0f8e15c439891e5004e2252017c00111ca04445a080330002005c0088b4111ca2d0c08b8009038a2d3c2d384c106561f14596876b128a0052000c0170022071c0048111000205bc02b804500aa2dac7a58b1f05f20b7c75b8b33005e2b7a02ac045002e071c0b7805707860154841841d002e02e408887c71d6e3f140f280b723c5015625386a30222005c0a3835702ce13043e387cb0e62424c75b879b1cae42048e588ff05f200c427e832500aa2c8443285ed087210ec2b991bd076e02bc38b86fd0a8a0d541c4405582223d2c1108ae0808b005c0e3816f00ae0444004861902ce009c3bf87c709821294253860102d603ea013c49b01721cc48498eb71f8a1c540f280b70be1000608882e9002e0044004804500aa01845af8b6b0bfa15ec3468b1f00022724300820305f21854050824d004d018617484a721061f1c75b82f900c23d2c4ad8b1c80c31a345b0405585d201543e3908316be10642bd81370d1a202423b860104061c1c04787bf21020cb42de922c80ab005c39890931d6e3f1484091cb03c6079407e85e7016e1132026c0170e62424c7e280372101011608882e9002e071c00480450122013402a8b7316f6132c0a98b8f01fa041c356831716520b2416f82b1118e0afc0a1405580c2002400b81c502220ba484180550f8a1f1c3e890890e621e1476880e907de04ec18c82990acd01360228057009a01861108ade809b002400b82fd223e15c424e883b0c1e07140488111038e420c3e387d10e621e7c3c28e572102028407e81eb089a112c026832d085a10ac05680bd002a03b4166813b080e0e6419392811639011608880170012007c022806116e62d9c5ad8b7b094e420c09c80230f8e15c45948731236a4792030c01f0222005c00481c50c0213043e2908900c22dac011822101d2159a030c01705fa044400f8009038a180426087c70e62395c05090b30ae242043e2908900aa041c074825f0272058202ac4cb16f9011600f841f002e071c02281c5007e180407e922e808b2dcc2658b8f008a193c25c87bf0852223a022cb5b16e601c40828b82807f0bf430783a7089900de8e591050d0900be3bf8162802300440178181160500ce46d8b4c805f00240888017005e110401984a7040608dc5b98131163e3d2c5b540338432005c01780b90222002404d8679161213043e387d10e62424c3c290811da20c9c07e8b0b1602126c4198543055e03245828b1306a61c548e584210be2179c1968176805f00bc2538219161100be0888009002e086404d8679160e130439287c716261cc417e8ed103f22c2a008c011022e2c0c2798b4e8023086458484cb1629002e17487d102ae1e141938319053e2f6a004c033005e002c00b8037002202440888009007e02e420e816b042e03b405f8044807f00cc017800b0956044400b803706ae36d426087c50f8e423c01f82f91d6e09946c7403f805e002c0048db500aa02ac01984ab02220044048803f1aca33ac3928060807f12ac6da84c10f8e424c01f8cff026e344a02ac033005e002c2558037002e019402a8d6519d61c946c740558222002c25584c10f8e1f148478033005e0d5c1324009806600bc088800b002e00dc0088091001202e420e821701da02fc022806501563aaa022c04519d6029c6bd404589560c148b0815f082619b46e84009805e002c00b8037038e01540048db5062607a40614009806600bc00584ab022200dc6b28d8f1ae23644004885501c21f1a01fc81d052634ec69a83dd1a9100ce00b8037038e05bc017800b095604440088091007e02ac0318317013a36d426082d70f8a1f1c3e880bf211e1cc43cf8785251e05742d885b3023200cc033804519d5019e7688d41064e35ea019c2fd038e127431e84db0d9615c42c586fb017a0cb421580331a0a4a0467f4063807e005c01b81c702de0156017800b015612ac6da84c10f8a422402a8d9124e235c202ac00b0f8a423c08884ab02ba04643e3873100220244022c19d103900fe00b8037038e05bc017800b01b60c4c00a8db5017e07a48b08d90805f002c2558111002e00dc008802f007e1ab418b804500aa018c17c82c902d6231c47d80ad0ac213043e387c91d6e1c0c692807b17da320414e85490c561a02031c02f0dde0154022803f001612ac088801100c20bdc2ff8063083a021426c887b1ad6104c8344063895623ec26087c7212642b447f857b19c101863778037062e002c2558111002234946768d7300f601dc8418413097244bc12e87c5010e166c6b3876b02320ec4415926880ab011401b8017007e00bc005811103ea004403286ef224e015410b84d910f641c202ac4ab11f60154676894319c1015625588fb09821f1c8498357215a359c4dc8d7301963612022c03f005e002c2558111002e00dc008809105d20c1440e829b054a0154022816b17ae1a345ed404582220044048800b006e0c1440e829b008a0ba425581f500c624f466e80610d1a336430c8cd680ab044400880910016005c01b8305103a0a9414884ab07160082023cd9311b635a201fc01700ce0be4017803f008e044401b80551b2605c46ba4067805e00fc023800b0956044400883810c4e01546778d9300d6361c177868d01b2) (ReplayFast.packedGroup 6 0x23ec26087c50f8e423c3988145224a224419c40118022002c0008009002e00a401880a911f60444004809100160004255801709821f143e3908f0e62424c37c8465239603f405085e723be11341a181a1004a00cc04386470232199c08f40339a360c8463f402582560bfc0978119004a13fc0ad80bf013d00c617e81f9034100a6005800106221b34134401f9afa008c67640199b2634941d18666802b3f1401b86f88023002c00084ab0222242c26087c50f8e423c3988011028a44946b58023046e338a008c00109560444005890b09821f1c84987310012005c008836305ee472c35c86f908ca179c2b880fd0142225a008c4ab121613043e290890f8e0bf430781f9009607f40d8842125524b5c2d483b11921002e00084ab0222002400b800b00220f0c05c8441003205ac00f840700ca005439e8731210219b407e840700523a142098dc7020e341a00ac317038e0c14255907f02be046405f8015251d00a62098032803f12ac088801706ae458426080bf0f8a1f1c3e882a9211e1cc43c2907f1cae42043fa803101261404148871707e2257c14f82930042261200cc3570222000400580110786005c0048441003e00a410c809b0032104c7a58cb4805300041ab8111001600441e180170012110400f8219005100d6495873c8067106c6d14029880e006404284131561007e18282e90956051c8b084c10f8a1f1c847873120fe395c84080310126140438b83f1049e1a8c49c912513f1004601980170012004418b81c7095604448b084c1017e1f143e387d1251e423c398878520fe395c84087f50232028407e82910b6a107c00ac0ed01120a247024011802a004400f80910432044418284070956026c06285ef0033104c65e4015802212ac08883570982018410c87c70e62420404d82a9020e3302008c009002e09bc372801101220c142558111103a0a4400c826709820a7c20c86bc8023005c17e84ab0222107c00f9161098202fc3e380650e62408c72b9081014203b404686c52202099a005c001060a0444255801706ae002c00881c7002a0f0c05c816f006a101c0328039012203b405f815f0e7a1d0c3988817210203f42da80290cda0112014c0b9012203b406a82db0166071c17c82c923ca07ac0128857005203dc25d80dd259501163fb888a80730d5c08882a9002e0d5c08881f50786071c0b78035095612fc18284ab0f8a1f1c847873120fe057c72b908100b6024c01885010e2e1c741f880d1081e275a01ac30505d212ac0a3916109821f143e382a9211e1cc483f8e572102024c01885010e2e1a441f8401580020c142558111002a024440e829100320152019c4130832011200cc7c50f8e423c398907f057a420200ac0110002005420f801f0dd6417200ac017038e12ac088800905fa107c00f9161098202fc3e380150e62395c84080a101fa42cc0f580ed01120234735859324d900460058001002200642038033012200d40088019080e005c05c8305095603b405f815f007208643254039895619b201ac091002e02e400481650b1e127c85883e91076180c34783bb077a0f541d5836501ae03b2019c0010016004400c8407002e02e408885bb00661bac01c8035228602fc004806501da05b4044917f1c361a7a01cc41b082600e2019c009002e163c858887523c602ec84c401987860c1408882e90956051c1ab916109821f143e3908f0e6241fc72b9081012600c4280871707e2093c3528219127500460338111095613043e387310fa21e143fa90810f8a099c1748147020e0a7c11d8c1503222eca005c0010012005c02b84290022071c01980b9032602cc0b786eb047e21e4005840700ca0134044808d003212342aa91ed10ae4abc16281ea809b02cc21480ed01aa12342aa85ce8017005c0e3816f07860c14255811106ae458426087c50f8e423c398802720fe395c84080930062140438b800b12be0fc2019c01100ae0004031840700b20132008c057000208dc036823709561304019801080db101c0088059860a12ac0888009002e0bf488f85651126162c2c280fd021a0244324908119021cbc282908f1019015e0008009002e015c375860d009a02e400880b300da101c20d841300b20fcc17d808a80b3368c02c8da480db005c0fa811105d212ac8b084c1017e08843e287c70fa2423c39880270f0a41fc72b90810fea03bc0188291072200840ea8de48023005c02680b90012044403684070836104c01c8091002100e60f38cf31b4600e46d2406d89560864260809b0f5a192a026c06d03ea013420984191b6e01646dc404d82220ba425584c104421f143e387d1211e1cc43c2907f1cae42043fa811901de00c407e8291072216d40268c2480db0184033c4190251019618281110522050440e4063802e071c00484ab0222458426080bf0f8a1f1c3e8908f0e621e1483f8e5721021fd408c80a101fa0a440a185b5011a03ac031809f00fd018e24784810696477a030c0090956044426087c50f8e1f4484787310f0a41fc84087f5023203f414885b50ec2013407f829f17f2303c24a8bba80af0024255801705fa447c2c7803300ab130420983d7008b08845fe4033802e002417e911f0b1e183c08887c50f8e1f4484787310f0a41fc84087f5023203f4148844d028616d4304402f81221074008c33d105e)) (q (ReplayFast.packedGroup 6 0x6c6878de11bd60b941838b870432008c66482af01e20a7c60e401b800200e400d8045008e3442022c001226e011440c805306f20154938854e80ab00046f189871a8d01160008ac9159e290c39a8a968037000400d803384422f2a00dc001055e01140198a430036088405f821f004229b2019c001226e206410f805300661b02029c0011bee2e22022c001226e385c10c8a7d19960114587404d8ee6207c4c140238002343c01181dd1a8900ce174803301e1011e0008d0b164a388c66d40338002090c14f873d1742008405f8032808b2064954404381ce3ba201cc21f000200e41108c1a807300040228037054200e456480471bc100e600080370946011401c8037000217cc1509107009642b43ff880510161dac3d887030f0a0f246f782190fea2d5c57c8b89161e2dbc2568043080e10745b1857b07621d94026840107fe02fc3f0404d88aa147a021c001054242b440587850fea2dbc10c8b0f15f22d5c5bb88050ed217cc1728043042e2cdc5b18221254215ec1d8840d09f6023a025c00104d5011e856880b0f0a1fd45bf40458002343400080371a1e0004685800115162c9418284b1005e45b401fc30505d21fd43b981690ef900e60008037007200fc6ef8037007200fc0228001170a31c44c382191a86331c5ce802f0efa1fd2022c001159500fe00083751bc20dd418387dd00022b2201cc039007700046864039800200dc1838d0b12b2343c5458631095e49bc0ca8811102e1cc43a18b2505ee0c1c2648506806f000400240338f2e19a2018c00109b20b42017c00100fa362467482a317d100a60008d5519ea0a846d6402380023d5a00fc00103f500660ac8f0b04d9005e258827e802b00046908d8906de2d22008c0011b9d002e05f866880130c1408a4001802a005c00881c7001604440008019017205bc0048091083a03b405f801f02d6008c01484131ad63d2c6714029822200040058015002e004400c81c702de02e4004841d012203b405f801f02d6008c25584c10f8e3f1475b81e50e7e478a011cd7d014e33b200fc02900a6104c6ba4009802e00440e3801902de0024059801500160004255811106ae0f4c26087c70e62424c014816b003e3f1475b91cb242e0b140f285e70be216bc017803100460472018c4ab09821f1c84991cb0e621be417b86a30f8a051c4cf8ce51a3a08f4184808702421ddc16b8099063900be157865104f217940c184ea805312ac26087c70cc200a4497806a8053071c25584c103d2252c3e34019802a005c008800b000212ac088800911f613043e287c7211e424c00c8031005200bc00b8d7d014e33b416f82b10c9a460a014c0310016000425581110052011a018c0090032024400084ab0222002c47d84c10f8e1cc400a80170022071c17e81c50052223416482df05620e0404b80870c0e08bc08c80ad028603f40a880a1118242cc439884306c201e2014c0010956002c47d84c10f8a422400b8011173a0e0443481ce803300042558111001623ec26087c72126005400b8011001200640e28029005f3adc17c87cf10b900a626087c70f3e35f46b38d731ab2008c19787ab027224b46764019800212ac00588fb09821f1c3cf8731002a005c00880191aea356c6bf81f71ad22234496813880330004255800b11f613043e29089211e005c0088311033e19ac74a8b9d0c5643d408c838108de073a00ac009002e005400c8025817200ba00cc0170022002c00084ab0222006447d84c10f8e1cc48498eb71f8a1be48e582f90351006600a80110016000425581110012005c47d84c10f8a1f1c8478731004a35cc33083df005200648c1402981220abc16f865119da010c73f80fd0286038c947827d0b6216f47758100804b00042558111001623ec26087c70f3e1cc40088009002e0bf40e2911f0c1e15c40128d691aea4a04196814f089a212467740258012005c17e911f0022071400084ab09821f14844908f002a071c0058311033e07a45ce8e950c560b341c081191dd6073c23783611085005600b8011038e002c00084ab022200540b78025004e1f1c0184025802e00440e3801502de002400580010956149c6b98d59098219843e28131211e01c46c2918300520d4c157901b17da03ac0dc8faa802b005c00580010956044448584c10f8e1cc48498015000212ac088800b121613043e387310012005c008841f004a35cc1ef802910f20062014cd591ae601c40828d84804b1d840e381c5007e03f473f82f480230094008800b000212ac0888009005212fc3e28033211e0a9a014c4ab002e11040d08029097d00ce17b86a3028e1f143e38731028a0c344c8829480531f143e390890e624aa42d48144804b005c00880b9001200bc00b8009000200447ae849b001604441b1802503fa00e43e28029006e423c32380328073005c0048f5d001600042558031022100de32882af09361f1c39890930e2a472c24385f10bce043c1a2880f0d39009600b8f5d06c6126c25586cd05aa16ec375855b004a0e0471180290063046c26040298f8a1f1c8478719023d009615781870bce184c31091cb0a7a1ffc34f85350b01004600581110002002400880290466009405488fb02220bdc351800b000212ac0a38357098200ec3e287c7211e1cc40a2830d0182031c0ae899106390096255801704de) (ReplayFast.packedGroup 6 0x1efc2cd84b90c9e012c21981f306a201d4094805904ae0364035809b026e12d40d74059825204e402c8115014603dc0c182290065016609b87ff10160d7402c407581da035c03f80e9096a10341d88f5121ee0ffa02cc08301de12d420688d080af04a409c816f043e00cc02b404b827205bc0248145008604a402981d300b2012c032c2210181012e019804a80b305bc02bc05901dd010e06b810f02061f340544021826a03540cb818e800300dc0b68049024200840d380430002074c02b814906b204ac01980788043008402140598092095c1498227020e3b2c07c40578432010e02484b90c9e1ab407680d700e201fc25a80cd03da03a4021810302b24a42024c2b10092193400f404980ae083c16182cd070a193c34f852f233a1562021c42900ea45bc096814c807b00f407380890226043402484ff0085015e01b86eb003e00240bb404d816e07ba023d00d0017002c0704045843e1df43bf908f003500a60a382430065006e25a8305003619a2005c0f5006e019410c804d008e044410f804500520634005404d8432011c053804d05320232026c03700ca03ec182821f008a0524019898305f20132014c03700ae019407a8029008e03ec05383050fba013417c818d0246260a014c059006e015c03282eb060600a40568111053602c2014c303006e01941758029016322f407d40ad80b200dc03282ab05f208b405383950f8203ea04ec2eb060e0c643be84b70ee61dfc398916d0fba05f2005c879001500e618d817e80130b243568317118e02b40e3809d02d60be405880b5032643b401c80a102360674004819f02f603da004c02d021202ac00482991cb1067e0bd808f01d207c408a419d80fe088403e411b85921ab418b88c7015a02740b582f921da00e405080850146046c2bd83a90f42201c09b80a8816b052c05a419b8336035c174809a83370b9417780a8813f073496a809f040e431c86484f0833306f491a86d4832b13848b44193862649ca0c8c0ab10c2024a0c7c313051d05e60bc85c10b86171c83a418b8dd2053c94b405b8d4a1a8c02d41878dd200c20c1c0e901b20a4c08a418181ae02a40818f4b00590106020917482ff16a49568c631cf60c8c408417b8af60f2c3e741598ffe423c0ac4179a0f641dc2e6906681630724058809f077e16420bbc15f044205ce10e80c682e31414466416f806e00b411080aa82db00b410c8700824305b40908219018d05b6109821f00e105a6758810e82cf08043c340cb806e032a0b2c0370ddd057e057821f017902d617c82e10c8605fc05a815e82c71bbc097803082c317140ef85cb0ba641ca0afc2c51c590256055809522da022a0add1e5003d0566038912500fd055e07f8647021d000600087ee82ab000470b415380021b020a8c0010e95053e000875880570004015414580023ab209dc001226d04e6000910682630004870412f80023cba095c00121e504a60008756824700043fe4121800230d208fc0011bcd04760008dc0823700045664119800236fa08bc001152d04560008d3282230004696410f80023482084c0011a89041e0008b76820b000469f4103800235e2080c00118d903fe0008d8081f700045ab40f98002290a07bc00116c503be0008b3681db00045a440eb80022e12074c0011ac503860008d5481bb00046c440db8002256206cc00119f9035e0008ce881a3000462140cb800231ca064c00118c9031e0008c54818b000463840c38002233a060c001179502fe0008bb6817b00045d040bb80022b92057c00117d102ae0008c1c8153000455440a780022ad2051c0011571026e0008a8a8133000456340978002307a04ac0011821024e0008a5c811f0004601408d80022fda045c0011835021e0008dcc810b00045604083800234e203fc0011add01f60008c0a80f700046574079800229f203bc001197101c60008c9680db00045b7406b8002340a033c0011b9501960008dae80c700046c640618002370a02dc0011bd501660008d9e80af00046d6404d800233d2023c001194501160008c5e8073071c86790b2805b00046c540258d5e1ac41ea40058002005c55480050b923152002c001192e2d2401280011ade33a40028d8b0fa63622012c001192e36045a48ce91ade00042d580cd0cea44946b1873d0e821cc43828ed1071e35e40128d54804700046c68d8b1dbe362200bc00b00020014251400b8002002c00b8a8b1a162c9466d8ead107d005e005802300020bac5648a43002e2a5a00cc125211e1db400c40238002008c0058ead0002441c01c81d30eae0bac0198b37044e3b2c5bb8319005a1dfc2bd802716c500e6000875700720a4c10f8c428073000410f8af900670bac35187f51cb22084016877d0efe15cc2bd87310df2040c11e8777012a02bc38b82190989008e00082710002008c0e9800b0eae441c0108033043243ca019c00105d61a8c3fa877d132208640228cc28043000419f400b8002002c019401b85b20572005c00104d6000401c82af003619440238053062a013414f8243182e2b94010873d0962002a026c2af05d601541b5804c80ab00041b84053843e00042fd40478002008c13881d3043200043f78b0f198624cc022829f176d011600084b105d61dcc3fa81230efa1dfc18e908f087e19da011c0010afd006e00080050072))) (q (q (ReplayFast.packedGroup 6 0x23fc8e580e90ae2179c05c9223016e2322000c0010021003616f80090021000e00985350006176c2ab918102ee074c466922300f60284030819d02f605ba001c01f001e0abc00985350626065c006855900060ccc0b88176801b003c009819706260014006801d01a605dc282809e801b004c29a8553004a003c0cb807b02de0abc01b801b0b6a03f40068555037e1d340c08571044200aa00dc00502de009c03d82af02660a0c34d85e723961ffc8448177031a005c00a80ec801f05dc008801304aa14d400d8291008209dc92190df03460024007804507f6000491b8021002e03b408780ff024a1ef40da8f928037004400982550a6a00dc01481c7062e00243a990df034601cc00783fb007a000400d8162807b0514010801701da043c07f8125073e3e3a01cc17b01d100a69218013802605dc06f80e5119a02442ac852f0416007a013c037000a1baa009c027002600dc15780050dd606ac002816f00f6057c04b80391f0602ea013c013000a009c00f91651ef9009e0b2801302be06ac15581988027007c03d8011004e004c0048029008e013c03280c5018e0a6c06840298012059401e850f0daa057a009c02702ca0044009803d0a1e011436a80288027005c0094027802200dc0008047009e012c00b80ed021e03fc0c08647004e1cf2027c7870ffe423c10f815701d9012e00880090002031c0348064808f004401b802d002e002410f80ca807302ec06180bf0072025a020c69502c900f618b81fe805700dc055857b0afa023c91180bc8053022c0b28037015603040178edd1d65008600b80ae803712e493440118022054c00882210176004410f8221009e05bc01b805b00fa0524175928d1022205c1278743003601ea008c10f01da004407f8125009e177400880ff00f201fc03184b3009e39f2008c06302de0084081816f00f60bdc076806300fe043c00885a702ce01444088275018e03a4849857101724a440ad80d6804301ec03f84290042126c00887151021008603d807f00a203a200ac07f251a018a009c01501fd004674f8168801721e40b288790016157407a8029083e00442148013235e04fc015802f2051004643c802b006e21e407a802920f2004c0a7400b90f203d40239127006e002c00881410026012a008c00b10f2011c8938133002200840208fef069a4a1c8638160802300dc155818a801721e402380290852002c0a0813f0042112c008915b0079002e21480290266002c2c3813d0bc649a2005c879008e04cc0a18113005e002a023c879000a00dc3744029805221e401b804709b2148c3744047806e0d9c374402980520aac43c8037032a00f6015906a805321e4014803709b203d4009402990f200a487a813324d2122c237865d002600dc8a88eaf005e014a014c429224e21e4099828b099e1974014926908fa122c01b801322a23abc31182511f92112402381b7218e05e401e815e805304cc14586650cba076c26788790b0e050c07e811308860154355802908c501562f38eaf1f923a840c8405185ee16e440387e50f421ffc3b590890af61a8c0a383b1251a10342d384b302f642dc18580510f164a043bc85d507fe029402a845500be033c8cd805880a740a480c8055203900fe25a803e809f04c409d80ec809700bc0c34045800a0aca01ac037015e02ec18280948017002c7d3902300ae012c80e915b2051002e7d390190016408a010d03f20ba002c7df401188fa11fc0084013803e06340bb401184f611a2003c00500f6021c0368007002201f416f821500ed004603d8005027601b40438007002201ac40c92a902aa004415782e900fa0a7c010400780ce004404e82a500f900160028037000e011400b800900a5001e0a88005806e00b400280dd000e035c2f9807b215a2014381879d015d001e0098009000d004e03d807f01da01c4186852301fe00dc01680cd0026031c03880ed061a00b4037867680270aac01a8676800b020c002801f05be001e0b980ae800b020c3288001000a01fc07f80ed096201ec01b802d0d460d6c18a81470302001c07487cf081a15ec1d887b90ffe06fc196877901fa10840794007855e44c404080b30936001c13c8555021612341a3801305fe013c24783eb01c609f40f08184804f0bdc84985b90f0e03a401380c681070544000801705be014a03ac075003d01ee04982210151018607480610231013602683e6802b005406b407980c61904087406180f2020c05180610fba0362030c0c900f20184042807a80c3028c004806101ee023c152809c810b08540474083860a03da03cc037023901d611682f905b6071c16491e5062606240f5406981a20a6405e4065818e03440808069107e195202cc37306bd002e1c1800a80af0df4005405586ee002a025c387001501262a3800a808b00042b54029892e049a010c31101e10006000804b006e01241b38180800301541828049000205bc02580650c9e00840cd81390f7e12e4014831904420a440af8133051100a618286a30efa1dfc4c8909325220114042821f005101163be908f060a12d4022815d11d20262025c001006e012402582cf030201640b7800100960b3c02b80990d52045a02bc0590002012c167816f00ae3d2c149810480b301240cd816f04ae096406d806b013601140a28ec0809701240cd816f0002) (ReplayFast.packedGroup 3 0x44004801e800b00040028177001e002c0e9816f00f600dc006800700a2018405c8074801b05bc03f801300e9002e002807b006e002c00b80ed01fe018c06b83110045002e0e9816f02ca002c00f802f001a01840ce8051001f054c031400d838e064c0a58091000600dc05c8841083a13640a78031006a01340d6805d03ca0b2a000c00300020abc0138005066a05dc0b7807b0006003400b80ed002a204484991cb0bce1a82006c00d003d0006000800e8027028405c8038801f007c007800d02ed003e00f8011062e011c03d8017028a035c08780af01fe010c113800f043a0192007c0ed0612071c00c87ff0f9e)) (q (ReplayFast.packedGroup 2 0x4a4000812f03a6002c3ee8256801704e403d803322da00fa004c007025e066c0088165027201ec01b802d01da043c06e807f01ae004c02186a3061217cc856822724fa1ffc402877701fa1db43b4870303821dd495080ff02ea12e40f781eb05861b7c370862b0cbe19648c2867d0b7e09441a08048800f) (q (ReplayFast.packedGroup 1 0xa006c037023e03ac019803a800700040028007002205940978003008a40a2005c0050002001c00480370a9202ac094807b00161f74035400b80f6) (ReplayFast.packedGroup 0 0x5dc03d81390002074c0028007025e0024094800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31722 : (runProg 6 (evenMask 217) (s31722,get4 s31722 0) p31722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h56 h64 h72 h76 h80 h84 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R (R (R Z7551 u44 44) u64 64) u108 108),(R u1 Z3 1)⟩,⟨Z1167,Z4652,Z1167,Z1167⟩,⟨Z1999,(R Z5384 u84 84),Z1999,Z1999⟩,⟨Z2968,Z5988,Z2968,Z2968⟩⟩,⟨⟨(R Z164 u8 8),(R Z4227 u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1404,(R Z5114 u78 78),Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z5522,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z6208 u44 44) u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z466,(R Z4340 u103 103),Z466,Z466⟩,⟨(R u29 Z1554 29),(R Z5223 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z5623,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3331,Z6550,Z3331,Z3331⟩⟩,⟨⟨Z927,Z4501,Z927,Z927⟩,⟨Z1830,(R Z5300 u79 79),Z1830,Z1830⟩,⟨Z2754,(R (R Z5738 u96 96) u112 112),Z2754,Z2754⟩,⟨Z3616,Z6696,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3942 u103 103),Z7706,(R u65 Z31 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4702 u112 112),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2083,(R Z5415 u84 84),Z2083,Z2083⟩,⟨Z2993,Z6016,Z2993,Z2993⟩⟩,⟨⟨Z247,(R Z4257 u84 84),Z247,Z247⟩,⟨Z1426,(R (R Z5139 u78 78) u96 96),Z1426,Z1426⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5543 u103 103),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3104 u108 108),Z6366,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z529,Z4382,Z529,Z529⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5240 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z5658 u96 96) u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3385,Z6584,Z3385,Z3385⟩⟩,⟨⟨(R Z985 u84 84),(R Z4527 u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1863,(R (R Z5322 u84 84) u112 112),Z1863,Z1863⟩,⟨(R u56 Z2791 56),(R Z5765 u103 103),(R u56 Z2791 56),(R u56 Z2791 56)⟩,⟨Z3675,(R (R Z6832 u44 44) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4147 u78 78) u96 96),(R Z7758 u64 64),(R u65 Z65 65)⟩,⟨Z1322,(R (R Z5066 u78 78) u79 79),Z1322,Z1322⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5443 u96 96),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3018,Z6078,Z3018,Z3018⟩⟩,⟨⟨Z314,(R Z4278 u84 84),Z314,Z314⟩,⟨(R u29 Z1483 29),(R (R (R Z5167 u78 78) u103 103) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5570,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3201,(R (R Z6422 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4425 u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1752,(R (R Z5259 u79 79) u96 96),Z1752,Z1752⟩,⟨(R u113 Z2617 113),Z5690,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,Z6622,Z3464,Z3464⟩⟩,⟨⟨Z1042,(R Z4549 u96 96),Z1042,Z1042⟩,⟨(R Z1920 u103 103),(R (R Z5341 u84 84) u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2841 56),(R Z5809 u112 112),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3739,(R Z6873 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4194 u79 79),(R Z7807 u64 64),(R u1 Z102 1)⟩,⟨Z1360,(R (R Z5086 u78 78) u84 84),Z1360,Z1360⟩,⟨(R Z2212 u44 44),(R Z5473 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3043,Z6134,Z3043,Z3043⟩⟩,⟨⟨(R u72 Z386 72),(R Z4308 u84 84),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1499 93),(R (R Z5201 u79 79) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),(R Z5599 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3261,(R (R Z6508 u44 44) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z750,Z4462,Z750,Z750⟩,⟨Z1799,(R Z5278 u79 79),Z1799,Z1799⟩,⟨Z2681,(R Z5719 u96 96),Z2681,Z2681⟩,⟨Z3547,(R (R (R Z6652 u44 44) u64 64) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z1128,(R Z4592 u103 103),Z1128,Z1128⟩,⟨Z1969,(R (R Z5364 u84 84) u96 96),Z1969,Z1969⟩,⟨(R u113 Z2934 113),(R Z5855 u112 112),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3826,(R (R Z7275 u44 44) u108 108),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3878,Z7585,(R u1 Z11 1)⟩,⟨(R Z1196 u88 88),Z4663,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2031,(R Z5389 u84 84),Z2031,Z2031⟩,⟨Z2978,Z5998,Z2978,Z2978⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),(R (R Z4236 u79 79) u112 112),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1409,(R Z5121 u78 78),Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R Z5527 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3083,Z6242,Z3083,Z3083⟩⟩,⟨⟨(R Z483 u12 12),(R Z4350 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1565 29),(R (R Z5227 u79 79) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R Z5633 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3339,Z6558,Z3339,Z3339⟩⟩,⟨⟨(R Z932 u84 84),Z4511,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1839 u44 44),(R (R Z5306 u79 79) u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2777,(R (R Z5744 u96 96) u112 112),Z2777,Z2777⟩,⟨Z3632,(R Z6706 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4123 u78 78) u79 79),(R Z7722 u64 64),(R u1 Z36 1)⟩,⟨(R u29 Z1267 29),Z4728,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2110 109),(R Z5420 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2998,Z6034,Z2998,Z2998⟩⟩,⟨⟨Z265,(R Z4262 u84 84),Z265,Z265⟩,⟨(R Z1439 u12 12),(R (R (R Z5143 u78 78) u96 96) u112 112),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2385 45),Z5550,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6379,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z536 u12 12),Z4388,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5245 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),Z5663,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3424,Z6594,Z3424,Z3424⟩⟩,⟨⟨Z992,(R Z4532 u96 96),Z992,Z992⟩,⟨(R Z1868 u108 108),(R Z5328 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2796 56),Z5776,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3703,(R (R Z6841 u44 44) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4159 u78 78) u103 103),(R (R Z7777 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z1330,(R (R Z5072 u78 78) u79 79),Z1330,Z1330⟩,⟨(R Z2184 u108 108),Z5453,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3028,Z6088,Z3028,Z3028⟩⟩,⟨⟨Z318,(R Z4286 u84 84),Z318,Z318⟩,⟨(R u93 Z1487 93),(R (R Z5178 u78 78) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2494 49),(R Z5579 u112 112),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3208,Z6430,Z3208,Z3208⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4431,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1759,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1759,Z1759⟩,⟨(R u56 Z2646 56),Z5705,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3489,(R (R Z6632 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1076 93),Z4553,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,(R Z5346 u84 84),Z1936,Z1936⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z5823 u103 103) u112 112),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3760,Z7082,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4203 u79 79),(R Z7816 u64 64),(R u65 Z117 65)⟩,⟨Z1376,(R (R Z5091 u78 78) u96 96),Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R (R Z5483 u103 103) u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3048,Z6146,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4314,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1503 29),(R (R Z5206 u79 79) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),(R (R Z5603 u96 96) u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3313 u96 96) u112 112),Z6518,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4471 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1812 u103 103),(R Z5284 u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2708 113),(R Z5724 u96 96),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3566,Z6660,Z3566,Z3566⟩⟩,⟨⟨Z1141,(R Z4604 u112 112),Z1141,Z1141⟩,⟨Z1974,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1974,Z1974⟩,⟨Z2949,(R Z5867 u112 112),Z2949,Z2949⟩,⟨Z3840,(R (R Z7355 u44 44) u108 108),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R (R (R Z7617 u44 44) u64 64) u108 108),(R u65 Z20 65)⟩,⟨Z1200,(R Z4676 u112 112),Z1200,Z1200⟩,⟨(R u56 Z2036 56),(R (R Z5398 u84 84) u112 112),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2985,(R (R Z6002 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R Z4246 u79 79),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1413,(R (R Z5127 u78 78) u96 96),Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R (R Z5534 u96 96) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3091,Z6270,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z500 76),Z4360,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1569 29),(R Z5232 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),(R Z5646 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,Z6570,Z3353,Z3353⟩⟩,⟨⟨Z957,(R Z4516 u96 96),Z957,Z957⟩,⟨Z1845,(R Z5313 u84 84),Z1845,Z1845⟩,⟨(R Z2781 u120 120),(R Z5751 u96 96),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3642,(R (R Z6772 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4131 u78 78),(R (R Z7734 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u93 Z1287 93),(R (R Z5058 u78 78) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5424,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3005,Z6052,Z3005,Z3005⟩⟩,⟨⟨(R u72 Z276 72),(R Z4266 u84 84),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u76 Z1455 76),(R Z5148 u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2395 45),Z5556,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6394,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z547 76),Z4400,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1729,(R Z5249 u79 79),Z1729,Z1729⟩,⟨(R u113 Z2603 113),Z5670,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3452,(R (R Z6604 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z999,(R (R Z4536 u96 96) u112 112),Z999,Z999⟩,⟨(R u45 Z1873 45),(R (R Z5332 u84 84) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2828,Z5786,Z2828,Z2828⟩,⟨Z3710,Z6861,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4171 u78 78) u112 112),(R Z7786 u64 64),Z88⟩,⟨Z1348,(R (R Z5076 u78 78) u84 84),Z1348,Z1348⟩,⟨(R Z2188 u108 108),(R Z5457 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3032,(R Z6100 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4294 u84 84) u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1491 93),(R Z5192 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2502 49),Z5586,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3234 u64 64),Z6442,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4442,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1765,(R Z5268 u79 79),Z1765,Z1765⟩,⟨Z2662,(R Z5710 u96 96),Z2662,Z2662⟩,⟨Z3498,(R (R Z6638 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z1091,Z4568,Z1091,Z1091⟩,⟨(R Z1945 u46 46),(R Z5351 u84 84),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z5835 u103 103),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,⟨Z3764,(R (R Z7138 u44 44) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4209 u79 79) u96 96),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u65 Z127 65)⟩,⟨Z1383,(R Z5103 u78 78),Z1383,Z1383⟩,⟨(R Z2240 u108 108),(R Z5500 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3052,(R Z6168 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z420 1),Z4321,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1507 29),(R (R Z5211 u79 79) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2521 113),Z5608,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,Z6536,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4481 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z5289 u79 79) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2734,(R (R Z5729 u96 96) u103 103),Z2734,Z2734⟩,⟨Z3581,(R Z6670 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R Z1145 u88 88),(R Z4624 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1984,(R Z5373 u84 84),Z1984,Z1984⟩,⟨Z2958,Z5939,Z2958,Z2958⟩,⟨Z3856,Z7495,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R Z7696 u64 64),(R u65 Z26 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4688,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 Z2044 56),(R Z5407 u84 84),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2989,Z6008,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z206 1),(R Z4252 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1418,(R Z5135 u78 78),Z1418,Z1418⟩,⟨(R u109 Z2328 109),(R Z5539 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3100,Z6350,Z3100,Z3100⟩⟩,⟨⟨Z512,Z4372,Z512,Z512⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5236 u79 79) u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R Z5654 u96 96),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R (R Z6576 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z980,(R (R Z4522 u96 96) u103 103),Z980,Z980⟩,⟨Z1854,(R Z5317 u84 84),Z1854,Z1854⟩,⟨(R Z2786 u120 120),Z5760,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3651,Z6807,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4135 u78 78),(R (R Z7748 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1307,(R (R (R Z5062 u78 78) u79 79) u96 96),Z1307,Z1307⟩,⟨Z2146,Z5429,Z2146,Z2146⟩,⟨Z3009,Z6066,Z3009,Z3009⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4271 u84 84) u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1471 29),(R (R Z5160 u78 78) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2420 109),(R (R Z5561 u103 103) u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6412,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4413,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1736,(R Z5255 u79 79),Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R (R Z5682 u103 103) u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3458,Z6612,Z3458,Z3458⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4545 u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1894,(R Z5337 u84 84),Z1894,Z1894⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z5795 u103 103),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3724,(R (R Z6865 u44 44) u108 108),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4188 u78 78),(R (R Z7800 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1356,(R (R (R Z5080 u78 78) u84 84) u103 103),Z1356,Z1356⟩,⟨Z2205,(R Z5462 u96 96),Z2205,Z2205⟩,⟨Z3037,Z6118,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z380 72),(R Z4302 u84 84),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1495 93),(R (R Z5196 u79 79) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z5591,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3245,Z6498,Z3245,Z3245⟩⟩,⟨⟨(R Z745 u16 16),(R Z4449 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1782,(R Z5274 u79 79),Z1782,Z1782⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z5715 u96 96),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3506,(R (R Z6643 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u24 Z1107 24),Z4583,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1962,(R (R Z5358 u84 84) u112 112),Z1962,Z1962⟩,⟨(R u49 Z2907 49),(R Z5845 u112 112),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3774,Z7210,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z139,(R Z4220 u79 79),(R Z7841 u64 64),Z139⟩,⟨Z1395,(R Z5108 u78 78),Z1395,Z1395⟩,⟨(R u45 Z2306 45),Z5508,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3067,Z6194,Z3067,Z3067⟩⟩,⟨⟨(R u65 Z452 65),Z4332,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1531 93),(R (R Z5217 u79 79) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),Z5615,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,(R (R Z6543 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z906,Z4492,Z906,Z906⟩,⟨Z1822,(R Z5295 u79 79),Z1822,Z1822⟩,⟨(R u56 Z2745 56),(R (R Z5733 u96 96) u112 112),(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3591,Z6680,Z3591,Z3591⟩⟩,⟨⟨(R u24 Z1154 24),(R Z4641 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1993,(R Z5380 u84 84),Z1993,Z1993⟩,⟨Z2962,Z5976,Z2962,Z2962⟩,⟨Z3863,(R (R Z7532 u44 44) u108 108),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7556 u64 64),(R u1 Z4 1)⟩,⟨Z1187,(R Z4654 u112 112),Z1187,Z1187⟩,⟨Z2001,(R (R Z5385 u84 84) u112 112),Z2001,Z2001⟩,⟨Z2973,Z5990,Z2973,Z2973⟩⟩,⟨⟨(R Z165 u12 12),(R Z4228 u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1406,(R Z5115 u78 78),Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R Z5524 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6210,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z476,Z4341,Z476,Z476⟩,⟨(R u29 Z1555 29),(R (R Z5224 u79 79) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R (R Z5627 u103 103) u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,Z6552,Z3333,Z3333⟩⟩,⟨⟨Z928,Z4504,Z928,Z928⟩,⟨Z1831,(R Z5301 u79 79),Z1831,Z1831⟩,⟨Z2768,(R Z5740 u96 96),Z2768,Z2768⟩,⟨Z3618,(R Z6698 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3947,(R Z7711 u64 64),(R u65 Z32 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4708 u112 112),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u45 Z2084 45),(R Z5416 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2994,(R Z6026 u64 64),Z2994,Z2994⟩⟩,⟨⟨Z255,(R Z4258 u84 84),Z255,Z255⟩,⟨Z1428,(R (R (R Z5140 u78 78) u96 96) u103 103),Z1428,Z1428⟩,⟨Z2382,(R Z5546 u112 112),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6368,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z530,Z4383,Z530,Z530⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5241 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R Z5660 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3412,Z6586,Z3412,Z3412⟩⟩,⟨⟨(R Z986 u84 84),(R Z4528 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1865 u108 108),(R Z5324 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2792 56),(R Z5766 u103 103),(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3677,Z6833,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4148 u78 78) u96 96),(R (R Z7769 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z1323,(R (R (R Z5068 u78 78) u79 79) u112 112),Z1323,Z1323⟩,⟨Z2181,(R Z5449 u112 112),Z2181,Z2181⟩,⟨Z3020,Z6080,Z3020,Z3020⟩⟩,⟨⟨Z315,(R Z4279 u84 84),Z315,Z315⟩,⟨(R u93 Z1484 93),(R (R Z5170 u78 78) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z5572 u112 112),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3205,(R (R Z6423 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4426 u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1753,(R (R (R Z5260 u79 79) u96 96) u103 103),Z1753,Z1753⟩,⟨Z2628,(R Z5699 u112 112),Z2628,Z2628⟩,⟨Z3465,(R Z6626 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4550 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1924,(R Z5342 u84 84),Z1924,Z1924⟩,⟨(R u56 Z2843 56),(R Z5810 u112 112),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3756,(R Z6882 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4196 u79 79),Z7808,(R u1 Z103 1)⟩,⟨Z1363,(R (R Z5087 u78 78) u84 84),Z1363,Z1363⟩,⟨Z2229,Z5474,Z2229,Z2229⟩,⟨Z3044,Z6136,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4311 u84 84),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1500,(R (R Z5202 u79 79) u84 84),Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R (R Z5600 u96 96) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3263,Z6510,Z3263,Z3263⟩⟩,⟨⟨Z830,Z4466,Z830,Z830⟩,⟨Z1800,(R (R Z5280 u79 79) u112 112),Z1800,Z1800⟩,⟨(R u49 Z2687 49),(R (R Z5720 u96 96) u112 112),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3550,Z6654,Z3550,Z3550⟩⟩,⟨⟨Z1138,Z4596,Z1138,Z1138⟩,⟨Z1971,(R (R (R Z5365 u84 84) u96 96) u103 103),Z1971,Z1971⟩,⟨(R u113 Z2939 113),(R Z5856 u112 112),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3827,(R (R (R Z7277 u44 44) u64 64) u108 108),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R Z7587 u64 64),(R u1 Z16 1)⟩,⟨(R Z1197 u88 88),Z4666,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,(R (R (R Z5392 u84 84) u103 103) u112 112),Z2032,Z2032⟩,⟨Z2979,Z5999,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z174 72),(R Z4242 u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1410,(R (R Z5122 u78 78) u112 112),Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z5529,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3085,Z6258,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z488 76),(R Z4352 u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1566 29),(R Z5228 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),(R Z5638 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3341,Z6562,Z3341,Z3341⟩⟩,⟨⟨(R Z933 u84 84),Z4512,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1842 u44 44),(R Z5310 u79 79),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2778,(R (R Z5745 u96 96) u112 112),Z2778,Z2778⟩,⟨Z3633,(R Z6710 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4124 u78 78) u79 79),(R Z7726 u64 64),(R u1 Z37 1)⟩,⟨Z1278,Z4729,Z1278,Z1278⟩,⟨(R u109 Z2115 109),Z5421,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,Z6036,Z2999,Z2999⟩⟩,⟨⟨Z267,(R Z4263 u84 84),Z267,Z267⟩,⟨(R u76 Z1442 76),(R (R Z5145 u78 78) u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2386 45),(R Z5551 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6382,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4390 u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5246 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R Z5664 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3427,(R Z6598 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4533 u96 96) u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1869 u108 108),(R (R Z5329 u84 84) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2797 56),Z5777,(R u56 Z2797 56),(R u56 Z2797 56)⟩,⟨Z3706,(R (R Z6849 u44 44) u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4160 u78 78) u103 103),(R (R Z7778 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1335,(R (R Z5073 u78 78) u84 84),Z1335,Z1335⟩,⟨(R Z2185 u108 108),(R Z5454 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3029,Z6090,Z3029,Z3029⟩⟩,⟨⟨Z319,(R Z4288 u84 84),Z319,Z319⟩,⟨(R u93 Z1488 93),(R (R Z5184 u78 78) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2497 49),(R Z5580 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3209,Z6434,Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4432,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1761,(R (R Z5265 u79 79) u96 96),Z1761,Z1761⟩,⟨(R u56 Z2647 56),Z5707,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3491,(R (R Z6634 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1077 93),Z4556,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R (R Z5347 u84 84) u112 112),Z1937,Z1937⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z5829 u103 103) u112 112),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,⟨Z3761,Z7091,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4204 u79 79),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u65 Z118 65)⟩,⟨Z1380,(R Z5096 u78 78),Z1380,Z1380⟩,⟨(R Z2237 u108 108),(R Z5486 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3049,Z6150,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4316,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5207 u79 79) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),(R Z5605 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z6526,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4472 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1813 u103 103),(R (R Z5285 u79 79) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z5725 u96 96) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3570,Z6664,Z3570,Z3570⟩⟩,⟨⟨(R Z1142 u88 88),Z4612,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,(R (R Z5370 u84 84) u96 96),Z1975,Z1975⟩,⟨Z2950,(R Z5868 u112 112),Z2950,Z2950⟩,⟨Z3843,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R Z7622 u64 64),(R u65 Z21 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4683,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u56 Z2038 56),(R Z5401 u84 84),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2986,(R (R Z6003 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z195 1),(R Z4247 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1414,(R Z5129 u78 78),Z1414,Z1414⟩,⟨(R u109 Z2324 109),(R Z5535 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3093,Z6278,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z501 76),Z4362,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1590 93),(R Z5233 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),Z5650,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3355,Z6572,Z3355,Z3355⟩⟩,⟨⟨Z959,(R Z4518 u96 96),Z959,Z959⟩,⟨Z1847,(R Z5314 u84 84),Z1847,Z1847⟩,⟨(R Z2782 u120 120),(R Z5752 u96 96),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3644,(R Z6778 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4132 u78 78),(R (R Z7741 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u93 Z1292 93),(R (R Z5059 u78 78) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z5425,Z2136,Z2136⟩,⟨Z3006,Z6058,Z3006,Z3006⟩⟩,⟨⟨(R u72 Z277 72),(R Z4267 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z5149 u78 78) u103 103),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u45 Z2396 45),Z5558,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3158,(R Z6398 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z548 76),(R Z4401 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1730,(R (R Z5250 u79 79) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2604 113),(R Z5675 u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3454,Z6606,Z3454,Z3454⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4541 u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u45 Z1879 45),(R Z5333 u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2831,(R (R Z5791 u103 103) u112 112),Z2831,Z2831⟩,⟨Z3715,(R Z6862 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4172 u78 78) u112 112),(R (R Z7797 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z1353,(R (R (R Z5077 u78 78) u84 84) u96 96),Z1353,Z1353⟩,⟨Z2189,(R Z5458 u96 96),Z2189,Z2189⟩,⟨Z3033,Z6102,Z3033,Z3033⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4295 u84 84) u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1492 93),(R (R Z5193 u79 79) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R Z5587 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3235 u64 64),(R Z6446 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4443,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1770,(R (R Z5269 u79 79) u103 103),Z1770,Z1770⟩,⟨Z2668,(R Z5711 u96 96),Z2668,Z2668⟩,⟨Z3500,(R (R Z6639 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z1095,(R Z4572 u112 112),Z1095,Z1095⟩,⟨(R Z1946 u46 46),(R (R Z5352 u84 84) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z5838 u112 112),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,⟨Z3765,(R (R Z7145 u44 44) u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4211 u79 79) u96 96),Z7833,(R u65 Z128 65)⟩,⟨Z1388,(R (R Z5104 u78 78) u96 96),Z1388,Z1388⟩,⟨Z2241,(R Z5501 u112 112),Z2241,Z2241⟩,⟨Z3054,Z6178,Z3054,Z3054⟩⟩,⟨⟨(R u1 Z421 1),(R Z4325 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1508 29),(R (R Z5214 u79 79) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,(R Z5609 u103 103),Z2522,Z2522⟩,⟨Z3318,Z6538,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4486,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R (R Z5290 u79 79) u103 103),Z1818,Z1818⟩,⟨(R u56 Z2736 56),(R (R Z5730 u96 96) u103 103),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3582,(R Z6672 u64 64),Z3582,Z3582⟩⟩,⟨⟨(R Z1147 u88 88),(R Z4628 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1987,(R Z5375 u84 84),Z1987,Z1987⟩,⟨Z2959,Z5954,Z2959,Z2959⟩,⟨Z3859,(R (R Z7515 u44 44) u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3914,(R (R Z7698 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u24 Z1212 24),Z4691,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u56 Z2047 56),(R (R Z5409 u84 84) u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2990,Z6010,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z207 1),(R Z4253 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1420,(R Z5136 u78 78),Z1420,Z1420⟩,⟨(R u109 Z2360 109),(R Z5540 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3101 u108 108),Z6358,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z524,(R Z4377 u96 96),Z524,Z524⟩,⟨Z1659,(R Z5237 u79 79),Z1659,Z1659⟩,⟨(R u113 Z2558 113),(R (R Z5655 u96 96) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,Z6578,Z3375,Z3375⟩⟩,⟨⟨Z981,(R (R Z4523 u96 96) u103 103),Z981,Z981⟩,⟨Z1856,(R Z5318 u84 84),Z1856,Z1856⟩,⟨Z2787,(R Z5761 u103 103),Z2787,Z2787⟩,⟨Z3656,(R (R Z6811 u44 44) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4136 u78 78),(R (R Z7750 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1310,(R (R Z5063 u78 78) u79 79),Z1310,Z1310⟩,⟨Z2156,Z5430,Z2156,Z2156⟩,⟨Z3011,Z6068,Z3011,Z3011⟩⟩,⟨⟨Z292,(R (R Z4272 u84 84) u96 96),Z292,Z292⟩,⟨(R u29 Z1472 29),(R Z5162 u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z5563 u103 103),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3195,Z6414,Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4417,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1737,(R Z5256 u79 79),Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R Z5684 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3460,Z6614,Z3460,Z3460⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4546 u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1905 109),(R Z5338 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z5797 u112 112),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3733,(R (R Z6866 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4190 u79 79) u84 84),(R (R Z7801 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z1357,(R (R Z5081 u78 78) u84 84),Z1357,Z1357⟩,⟨Z2209,(R Z5463 u96 96),Z2209,Z2209⟩,⟨Z3038,Z6120,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4303 u84 84),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z5197 u79 79) u84 84) u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R Z5593 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3258,Z6500,Z3258,Z3258⟩⟩,⟨⟨(R Z746 u16 16),(R Z4450 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1783,(R Z5275 u79 79),Z1783,Z1783⟩,⟨(R Z2678 u84 84),(R Z5716 u96 96),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3517,(R (R Z6644 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u24 Z1108 24),Z4584,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1963,(R Z5361 u84 84),Z1963,Z1963⟩,⟨Z2916,(R Z5846 u112 112),Z2916,Z2916⟩,⟨Z3799,Z7216,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4223 u79 79) u103 103),(R Z7845 u64 64),Z141⟩,⟨Z1396,(R Z5109 u78 78),Z1396,Z1396⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5510 u96 96),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6198,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z455,Z4334,Z455,Z455⟩,⟨(R u93 Z1533 93),(R Z5219 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z5616,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3323,(R (R Z6544 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z907,(R Z4493 u112 112),Z907,Z907⟩,⟨Z1824,(R Z5296 u79 79),Z1824,Z1824⟩,⟨(R u56 Z2748 56),(R Z5735 u96 96),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3613,(R Z6688 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u24 Z1155 24),(R Z4644 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1995,(R Z5381 u84 84),Z1995,Z1995⟩,⟨Z2963,Z5978,Z2963,Z2963⟩,⟨Z3866,(R (R Z7539 u44 44) u108 108),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R Z7563 u64 64),(R u1 Z7 1)⟩,⟨Z1193,(R Z4656 u112 112),Z1193,Z1193⟩,⟨Z2002,(R Z5387 u84 84),Z2002,Z2002⟩,⟨Z2975,Z5994,Z2975,Z2975⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),(R Z4231 u79 79),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1407,(R (R Z5116 u78 78) u96 96),Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z5525,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3079,Z6218,Z3079,Z3079⟩⟩,⟨⟨Z477,Z4342,Z477,Z477⟩,⟨(R u29 Z1556 29),(R Z5225 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),(R Z5629 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,Z6554,Z3335,Z3335⟩⟩,⟨⟨(R Z930 u84 84),Z4505,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1834,(R (R Z5304 u79 79) u112 112),Z1834,Z1834⟩,⟨Z2769,(R Z5741 u96 96),Z2769,Z2769⟩,⟨Z3619,(R Z6700 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3950,(R (R Z7713 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1254,Z4722,Z1254,Z1254⟩,⟨(R u45 Z2089 45),(R Z5417 u84 84),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2995,Z6030,Z2995,Z2995⟩⟩,⟨⟨Z256,(R Z4260 u84 84),Z256,Z256⟩,⟨Z1431,(R (R Z5141 u78 78) u96 96),Z1431,Z1431⟩,⟨(R u45 Z2383 45),Z5548,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6374 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z531,Z4384,Z531,Z531⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5242 u79 79) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),(R Z5661 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3413,Z6588,Z3413,Z3413⟩⟩,⟨⟨Z988,(R Z4529 u96 96),Z988,Z988⟩,⟨(R Z1866 u108 108),(R Z5325 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2793 56),(R Z5767 u103 103),(R u56 Z2793 56),(R u56 Z2793 56)⟩,⟨Z3680,Z6835,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4152 u78 78),(R Z7775 u64 64),(R u65 Z67 65)⟩,⟨Z1327,(R (R Z5070 u78 78) u79 79),Z1327,Z1327⟩,⟨Z2182,Z5451,Z2182,Z2182⟩,⟨Z3021,Z6082,Z3021,Z3021⟩⟩,⟨⟨Z316,(R Z4280 u84 84),Z316,Z316⟩,⟨(R u93 Z1485 93),(R (R Z5171 u78 78) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),Z5574,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3206,Z6426,Z3206,Z3206⟩⟩,⟨⟨Z618,(R Z4427 u96 96),Z618,Z618⟩,⟨Z1755,(R (R Z5261 u79 79) u96 96),Z1755,Z1755⟩,⟨(R u56 Z2634 56),(R Z5700 u112 112),(R u56 Z2634 56),(R u56 Z2634 56)⟩,⟨Z3467,(R (R Z6630 u44 44) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z1065,(R Z4551 u96 96),Z1065,Z1065⟩,⟨Z1930,(R Z5343 u84 84),Z1930,Z1930⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z5818 u103 103) u112 112),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3758,Z6951,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4201 u79 79),(R Z7811 u64 64),(R u1 Z104 1)⟩,⟨Z1368,(R Z5088 u78 78),Z1368,Z1368⟩,⟨Z2232,(R Z5476 u112 112),Z2232,Z2232⟩,⟨Z3045,Z6138,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4312 u84 84),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z5203 u79 79) u84 84) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R Z5601 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3291,Z6512,Z3291,Z3291⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4467,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1801,(R Z5282 u79 79),Z1801,Z1801⟩,⟨(R u49 Z2688 49),(R Z5722 u96 96),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3555,Z6656,Z3555,Z3555⟩⟩,⟨⟨Z1139,Z4600,Z1139,Z1139⟩,⟨Z1972,(R (R Z5366 u84 84) u96 96),Z1972,Z1972⟩,⟨Z2942,Z5862,Z2942,Z2942⟩,⟨Z3829,Z7309,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R (R Z7612 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R Z1198 u88 88),Z4671,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2033 56),(R (R Z5394 u84 84) u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2983,Z6000,Z2983,Z2983⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),(R Z4243 u79 79),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1411,(R Z5124 u78 78),Z1411,Z1411⟩,⟨(R u109 Z2321 109),(R Z5532 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3087,Z6262,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z489 76),Z4357,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1567 29),(R Z5229 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),(R Z5644 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,(R Z6566 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z934,(R Z4513 u96 96),Z934,Z934⟩,⟨(R Z1843 u44 44),(R Z5311 u79 79),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2779,(R (R Z5746 u96 96) u112 112),Z2779,Z2779⟩,⟨Z3635,(R (R Z6757 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4126 u78 78) u84 84),(R Z7729 u64 64),(R u1 Z38 1)⟩,⟨(R u93 Z1281 93),Z4732,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),Z5422,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3000,Z6046,Z3000,Z3000⟩⟩,⟨⟨(R Z268 u8 8),(R Z4264 u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1443,(R (R Z5146 u78 78) u96 96),Z1443,Z1443⟩,⟨(R u45 Z2393 45),Z5553,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6386,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4392 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1712,(R (R Z5247 u79 79) u96 96),Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R Z5667 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3428,(R Z6600 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4534 u96 96) u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1870 u108 108),(R Z5330 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2804,(R Z5780 u112 112),Z2804,Z2804⟩,⟨Z3707,(R (R Z6856 u44 44) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4168 u78 78),(R (R Z7779 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1341,(R (R Z5074 u78 78) u84 84),Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R Z5455 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3030,Z6092,Z3030,Z3030⟩⟩,⟨⟨Z320,(R Z4292 u84 84),Z320,Z320⟩,⟨(R u93 Z1489 93),(R (R Z5185 u78 78) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2498 49),Z5584,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3211,Z6436,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4434,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1762,(R (R Z5266 u79 79) u96 96),Z1762,Z1762⟩,⟨Z2648,(R Z5708 u96 96),Z2648,Z2648⟩,⟨Z3493,(R (R Z6635 u44 44) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4560 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,(R Z5349 u84 84),Z1940,Z1940⟩,⟨(R u56 Z2852 56),(R (R Z5830 u103 103) u112 112),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3762,(R Z7106 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4206 u79 79),(R (R Z7824 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1381,(R (R Z5097 u78 78) u112 112),Z1381,Z1381⟩,⟨(R Z2238 u108 108),(R Z5494 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3050,Z6154,Z3050,Z3050⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4317,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1505 29),(R Z5208 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),(R Z5606 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z6530 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4475,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z5286 u79 79) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z5726 u96 96) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3572,Z6666,Z3572,Z3572⟩⟩,⟨⟨(R Z1143 u88 88),Z4616,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,(R (R Z5371 u84 84) u96 96),Z1976,Z1976⟩,⟨Z2952,Z5879,Z2952,Z2952⟩,⟨Z3852,Z7490,Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R Z7629 u64 64),(R u65 Z22 65)⟩,⟨(R u24 Z1206 24),Z4684,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2041,(R Z5402 u84 84),Z2041,Z2041⟩,⟨Z2987,(R (R Z6004 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z200 1),(R Z4248 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1415,(R (R Z5130 u78 78) u103 103),Z1415,Z1415⟩,⟨(R u109 Z2325 109),(R Z5536 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3096,Z6286,Z3096,Z3096⟩⟩,⟨⟨Z505,Z4364,Z505,Z505⟩,⟨(R u93 Z1592 93),(R Z5234 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),Z5652,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R (R Z6574 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z960,(R Z4520 u96 96),Z960,Z960⟩,⟨Z1848,(R Z5315 u84 84),Z1848,Z1848⟩,⟨(R Z2783 u120 120),(R Z5753 u103 103),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3645,(R (R Z6799 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4133 u78 78),Z7745,(R u1 Z42 1)⟩,⟨(R u93 Z1293 93),(R (R Z5060 u78 78) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2144,(R Z5426 u112 112),Z2144,Z2144⟩,⟨Z3007,Z6060,Z3007,Z3007⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4269 u84 84) u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1468 29),(R (R Z5152 u78 78) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2397 45),(R Z5559 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3180 u64 64),Z6406,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z558,Z4409,Z558,Z558⟩,⟨Z1734,(R Z5251 u79 79),Z1734,Z1734⟩,⟨(R u113 Z2605 113),Z5677,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3455,Z6608,Z3455,Z3455⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4543 u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u45 Z1880 45),(R Z5334 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5793 u103 103),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3716,(R (R Z6863 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4184 u78 78),(R (R Z7798 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z1354,(R (R Z5078 u78 78) u84 84),Z1354,Z1354⟩,⟨Z2203,(R (R Z5459 u96 96) u112 112),Z2203,Z2203⟩,⟨Z3034,Z6106,Z3034,Z3034⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4296 u84 84) u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1493 93),(R (R Z5194 u79 79) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z5588,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3237,(R Z6448 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4446,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1771,(R Z5270 u79 79),Z1771,Z1771⟩,⟨(R Z2675 u120 120),(R (R Z5712 u96 96) u112 112),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3501,(R (R Z6640 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u24 Z1098 24),Z4580,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1948 u46 46),(R Z5353 u84 84),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u56 Z2861 56) u64 64),Z5840,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z3767,(R (R Z7153 u44 44) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4212 u79 79) u96 96),(R Z7836 u64 64),(R u65 Z129 65)⟩,⟨Z1391,(R Z5106 u78 78),Z1391,Z1391⟩,⟨(R u45 Z2302 45),Z5506,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3056,Z6182,Z3056,Z3056⟩⟩,⟨⟨(R u65 Z441 65),(R Z4326 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1509 29),(R Z5215 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),(R Z5612 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,Z6540,Z3319,Z3319⟩⟩,⟨⟨Z883,Z4487,Z883,Z883⟩,⟨Z1819,(R (R Z5291 u79 79) u103 103),Z1819,Z1819⟩,⟨(R u56 Z2737 56),(R (R Z5731 u96 96) u103 103),(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3585,Z6674,Z3585,Z3585⟩⟩,⟨⟨Z1148,(R (R Z4632 u103 103) u112 112),Z1148,Z1148⟩,⟨Z1989,(R Z5376 u84 84),Z1989,Z1989⟩,⟨Z2960,Z5956,Z2960,Z2960⟩,⟨Z3860,Z7519,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3922,(R Z7704 u64 64),(R u65 Z28 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4692,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u72 Z2069 72),(R (R Z5410 u84 84) u112 112),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2991,Z6012,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z221 65),(R Z4254 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1422,(R Z5137 u78 78),Z1422,Z1422⟩,⟨(R u109 Z2361 109),(R Z5541 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3102 u108 108),Z6360,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z525,(R Z4378 u96 96),Z525,Z525⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5238 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z5656 u96 96),Z2575,Z2575⟩,⟨Z3382,Z6580,Z3382,Z3382⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4524 u96 96) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1857,(R (R Z5319 u84 84) u103 103),Z1857,Z1857⟩,⟨(R u56 Z2789 56),(R Z5762 u103 103),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3668,Z6812,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4144 u78 78),(R (R Z7752 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1317,(R (R Z5064 u78 78) u79 79),Z1317,Z1317⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5432 u96 96),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3012,Z6070,Z3012,Z3012⟩⟩,⟨⟨(R Z298 u78 78),(R Z4276 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1475 29),(R Z5163 u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z5564 u103 103),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3196,Z6416,Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4421,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1749,(R Z5257 u79 79),Z1749,Z1749⟩,⟨(R u113 Z2615 113),(R Z5685 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3462,Z6618,Z3462,Z3462⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4547 u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1906 109),(R Z5339 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z5802 u112 112),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3735,(R (R Z6867 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4192 u79 79) u84 84),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u1 Z100 1)⟩,⟨Z1358,(R (R (R Z5083 u78 78) u84 84) u112 112),Z1358,Z1358⟩,⟨(R Z2210 u44 44),Z5464,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3041,Z6126,Z3041,Z3041⟩⟩,⟨⟨(R u72 Z383 72),(R Z4306 u84 84),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1497 93),(R (R Z5199 u79 79) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z5596,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3259,Z6502,Z3259,Z3259⟩⟩,⟨⟨(R Z747 u16 16),Z4458,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1788,(R Z5276 u79 79),Z1788,Z1788⟩,⟨(R (R Z2679 u84 84) u120 120),(R (R Z5717 u96 96) u103 103),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3521,(R (R Z6646 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u24 Z1111 24),Z4588,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1966,(R Z5362 u84 84),Z1966,Z1966⟩,⟨(R u113 Z2921 113),Z5852,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3801,(R (R Z7258 u44 44) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4224 u79 79) u103 103),(R Z7850 u64 64),(R (R Z162 u8 8) u12 12)⟩,⟨Z1400,(R (R Z5110 u78 78) u112 112),Z1400,Z1400⟩,⟨(R u109 Z2313 109),(R Z5516 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3074 u64 64),Z6202,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z459,Z4336,Z459,Z459⟩,⟨(R u93 Z1535 93),(R Z5220 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2527 49),(R Z5620 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,Z6546,Z3325,Z3325⟩⟩,⟨⟨Z908,(R Z4494 u112 112),Z908,Z908⟩,⟨Z1825,(R Z5297 u79 79),Z1825,Z1825⟩,⟨(R u56 Z2749 56),(R Z5736 u96 96),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3614,Z6690,Z3614,Z3614⟩⟩,⟨⟨(R u24 Z1158 24),(R Z4648 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1996,(R (R Z5382 u84 84) u103 103),Z1996,Z1996⟩,⟨Z2965,Z5980,Z2965,Z2965⟩,⟨Z3868,(R (R Z7547 u44 44) u108 108),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,Z7582,(R u1 Z8 1)⟩,⟨(R Z1195 u88 88),Z4662,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2030,(R Z5388 u84 84),Z2030,Z2030⟩,⟨Z2976,Z5996,Z2976,Z2976⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),(R Z4232 u79 79),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1408,(R (R Z5119 u78 78) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z5526,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3080,Z6238,Z3080,Z3080⟩⟩,⟨⟨Z478,Z4348,Z478,Z478⟩,⟨(R u29 Z1557 29),(R Z5226 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2532 49),(R Z5630 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3337,Z6556,Z3337,Z3337⟩⟩,⟨⟨(R Z931 u84 84),Z4506,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1837,(R (R Z5305 u79 79) u112 112),Z1837,Z1837⟩,⟨Z2770,(R Z5742 u96 96),Z2770,Z2770⟩,⟨Z3620,Z6702,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3970,(R (R (R Z7717 u44 44) u64 64) u108 108),Z35⟩,⟨(R u29 Z1255 29),Z4727,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2107,Z5419,Z2107,Z2107⟩,⟨Z2997,Z6032,Z2997,Z2997⟩⟩,⟨⟨Z264,(R Z4261 u84 84),Z264,Z264⟩,⟨(R Z1437 u12 12),(R (R Z5142 u78 78) u96 96),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2384 45),Z5549,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6378,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z533 u12 12),Z4386,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5244 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R Z5662 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3417,Z6590,Z3417,Z3417⟩⟩,⟨⟨(R u24 Z990 24),(R Z4531 u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1867,(R Z5327 u84 84),Z1867,Z1867⟩,⟨(R u56 Z2795 56),Z5772,(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z3684,(R Z6838 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4156 u78 78),(R (R Z7776 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1329,(R (R Z5071 u78 78) u79 79),Z1329,Z1329⟩,⟨(R Z2183 u108 108),Z5452,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3026,Z6086,Z3026,Z3026⟩⟩,⟨⟨Z317,(R (R Z4284 u84 84) u103 103),Z317,Z317⟩,⟨(R u93 Z1486 93),(R (R Z5173 u78 78) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2493 49),(R Z5578 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3207,Z6428,Z3207,Z3207⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4428 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1756,(R (R Z5262 u79 79) u96 96),Z1756,Z1756⟩,⟨(R u56 Z2645 56),(R Z5701 u112 112),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3488,(R (R Z6631 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4552 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1934,(R (R Z5344 u84 84) u103 103),Z1934,Z1934⟩,⟨(R u56 Z2846 56),(R Z5821 u103 103),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3759,Z6954,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4202 u79 79),(R Z7814 u64 64),(R u65 Z115 65)⟩,⟨Z1370,(R Z5089 u78 78),Z1370,Z1370⟩,⟨Z2235,(R Z5481 u103 103),Z2235,Z2235⟩,⟨Z3046,(R (R Z6142 u44 44) u108 108),Z3046,Z3046⟩⟩,⟨⟨(R u72 Z392 72),Z4313,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1502 29),(R (R Z5205 u79 79) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R Z5602 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3311 u112 112) u120 120),Z6516,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4469 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1811,(R Z5283 u79 79),Z1811,Z1811⟩,⟨Z2705,(R Z5723 u96 96),Z2705,Z2705⟩,⟨Z3564,Z6658,Z3564,Z3564⟩⟩,⟨⟨Z1140,(R Z4602 u112 112),Z1140,Z1140⟩,⟨Z1973,(R (R Z5367 u84 84) u96 96),Z1973,Z1973⟩,⟨Z2946,(R Z5866 u112 112),Z2946,Z2946⟩,⟨Z3830,(R (R Z7313 u44 44) u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R (R Z7616 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z1199 u88 88),Z4672,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,(R (R Z5395 u84 84) u103 103),Z2035,Z2035⟩,⟨Z2984,(R (R Z6001 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u72 Z180 72),(R Z4244 u79 79),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1412,(R Z5126 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2322 109),(R Z5533 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3089,(R (R Z6266 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z499 76),Z4358,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1568 29),(R (R Z5230 u79 79) u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),(R Z5645 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R Z6568 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z936,(R Z4515 u96 96),Z936,Z936⟩,⟨(R Z1844 u44 44),(R Z5312 u79 79),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2780,(R Z5750 u96 96),Z2780,Z2780⟩,⟨Z3639,Z6768,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4128 u78 78) u84 84),(R Z7731 u64 64),(R u1 Z39 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5057 u78 78) u79 79) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R Z5423 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3003,Z6050,Z3003,Z3003⟩⟩,⟨⟨(R Z270 u8 8),(R Z4265 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u76 Z1449 76),(R (R Z5147 u78 78) u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2394 45),(R Z5554 u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6390,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),Z4396,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1723,(R Z5248 u79 79),Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z5669,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3451,(R (R Z6602 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4535 u96 96) u112 112),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1871,(R Z5331 u84 84),Z1871,Z1871⟩,⟨Z2807,(R Z5781 u112 112),Z2807,Z2807⟩,⟨Z3708,Z6859,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4169 u78 78) u112 112),(R (R (R Z7781 u44 44) u64 64) u108 108),Z87⟩,⟨Z1347,(R (R Z5075 u78 78) u84 84),Z1347,Z1347⟩,⟨Z2187,(R (R Z5456 u96 96) u103 103),Z2187,Z2187⟩,⟨Z3031,(R Z6098 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4293 u84 84) u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1490 93),(R (R Z5186 u78 78) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2499 49),Z5585,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3232 u64 64),Z6438,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4440 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1763,(R (R Z5267 u79 79) u96 96),Z1763,Z1763⟩,⟨Z2652,(R (R Z5709 u96 96) u103 103),Z2652,Z2652⟩,⟨Z3495,(R (R Z6636 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1083 93),Z4564,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,(R Z5350 u84 84),Z1943,Z1943⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z5831 u103 103) u112 112),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3763,(R (R Z7130 u44 44) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4207 u79 79),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u65 Z126 65)⟩,⟨Z1382,(R Z5100 u78 78),Z1382,Z1382⟩,⟨(R Z2239 u108 108),Z5497,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3051,Z6156,Z3051,Z3051⟩⟩,⟨⟨(R u1 Z408 1),Z4318,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1506 29),(R Z5209 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2519 113),(R Z5607 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z6534,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4476,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,(R (R (R Z5287 u79 79) u103 103) u112 112),Z1815,Z1815⟩,⟨Z2731,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2731,Z2731⟩,⟨Z3575,Z6668,Z3575,Z3575⟩⟩,⟨⟨(R Z1144 u88 88),Z4620,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1983,(R (R Z5372 u84 84) u96 96),Z1983,Z1983⟩,⟨Z2953,Z5899,Z2953,Z2953⟩,⟨Z3854,(R (R Z7494 u44 44) u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R Z7631 u64 64),(R u65 Z23 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4686,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u56 Z2042 56),(R (R Z5403 u84 84) u112 112),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2988,Z6006,Z2988,Z2988⟩⟩,⟨⟨(R u1 Z201 1),(R Z4251 u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1417,(R (R Z5133 u78 78) u112 112),Z1417,Z1417⟩,⟨(R u109 Z2326 109),(R (R Z5537 u96 96) u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u108 108),(R Z6290 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z510 u78 78),Z4365,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1594 93),(R Z5235 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2556 113),(R Z5653 u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,(R (R Z6575 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z979,(R (R Z4521 u96 96) u103 103),Z979,Z979⟩,⟨Z1850,(R (R Z5316 u84 84) u96 96),Z1850,Z1850⟩,⟨(R Z2784 u120 120),Z5758,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3649,(R Z6805 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4134 u78 78),(R Z7747 u64 64),(R u1 Z43 1)⟩,⟨Z1304,(R (R Z5061 u78 78) u79 79),Z1304,Z1304⟩,⟨Z2145,Z5428,Z2145,Z2145⟩,⟨Z3008,Z6062,Z3008,Z3008⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4270 u84 84) u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1469 29),(R (R Z5157 u78 78) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),(R Z5560 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6410,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4412,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1735,(R (R Z5253 u79 79) u112 112),Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R Z5680 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3456,Z6610,Z3456,Z3456⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4544 u96 96),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 Z1886 45),(R (R Z5335 u84 84) u112 112),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2835 u120 120),(R Z5794 u103 103),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3719,(R (R Z6864 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4187 u78 78),(R (R Z7799 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1355,(R (R Z5079 u78 78) u84 84),Z1355,Z1355⟩,⟨Z2204,(R Z5461 u96 96),Z2204,Z2204⟩,⟨Z3035,Z6114,Z3035,Z3035⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4301 u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1494 93),(R (R Z5195 u79 79) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z5589,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3242,Z6494,Z3242,Z3242⟩⟩,⟨⟨Z741,Z4447,Z741,Z741⟩,⟨Z1773,(R (R Z5272 u79 79) u112 112),Z1773,Z1773⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z5714 u96 96),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3505,(R (R Z6642 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z1105,Z4581,Z1105,Z1105⟩,⟨Z1956,(R Z5354 u84 84),Z1956,Z1956⟩,⟨(R u49 Z2895 49),(R Z5844 u112 112),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3773,(R Z7169 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4216 u79 79),(R Z7839 u64 64),(R u65 Z130 65)⟩,⟨Z1394,(R (R Z5107 u78 78) u103 103),Z1394,Z1394⟩,⟨(R u45 Z2303 45),Z5507,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3061,Z6190,Z3061,Z3061⟩⟩,⟨⟨(R u65 Z447 65),(R Z4328 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1510 29),(R Z5216 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2524 49),Z5614,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z6542 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z894,Z4491,Z894,Z894⟩,⟨Z1821,(R (R Z5293 u79 79) u112 112),Z1821,Z1821⟩,⟨(R u56 Z2738 56),(R Z5732 u96 96),(R u56 Z2738 56),(R u56 Z2738 56)⟩,⟨Z3589,Z6676,Z3589,Z3589⟩⟩,⟨⟨(R u24 Z1152 24),(R Z4640 u103 103),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1990,(R (R Z5377 u84 84) u112 112),Z1990,Z1990⟩,⟨Z2961,Z5974,Z2961,Z2961⟩,⟨Z3861,(R Z7521 u64 64),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3923,(R (R Z7705 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4697 u112 112),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z5411 u84 84) u112 112),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z2992,Z6014,Z2992,Z2992⟩⟩,⟨⟨Z244,(R Z4256 u84 84),Z244,Z244⟩,⟨Z1424,(R (R Z5138 u78 78) u96 96),Z1424,Z1424⟩,⟨(R u109 Z2363 109),Z5542,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3103 u108 108),Z6362,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z528,Z4381,Z528,Z528⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5239 u79 79) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R Z5657 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3384,Z6582,Z3384,Z3384⟩⟩,⟨⟨(R Z984 u84 84),(R Z4525 u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1860,(R Z5320 u84 84),Z1860,Z1860⟩,⟨(R u56 Z2790 56),(R (R Z5763 u103 103) u112 112),(R u56 Z2790 56),(R u56 Z2790 56)⟩,⟨Z3672,(R Z6817 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4146 u78 78) u96 96),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u65 Z64 65)⟩,⟨Z1321,(R (R (R Z5065 u78 78) u79 79) u103 103),Z1321,Z1321⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5435 u103 103),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3016,(R (R Z6074 u44 44) u108 108),Z3016,Z3016⟩⟩,⟨⟨Z300,(R Z4277 u84 84),Z300,Z300⟩,⟨(R u29 Z1476 29),(R Z5164 u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z5567 u112 112),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3198,Z6418,Z3198,Z3198⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4422,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1751,(R (R Z5258 u79 79) u96 96),Z1751,Z1751⟩,⟨(R u113 Z2616 113),(R Z5688 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,Z6620,Z3463,Z3463⟩⟩,⟨⟨Z1009,(R Z4548 u96 96),Z1009,Z1009⟩,⟨(R u109 Z1917 109),(R Z5340 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2839 u103 103),(R Z5808 u112 112),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3738,(R (R (R Z6868 u44 44) u64 64) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4193 u79 79),Z7804,(R u1 Z101 1)⟩,⟨Z1359,(R (R Z5085 u78 78) u84 84),Z1359,Z1359⟩,⟨(R Z2211 u44 44),(R Z5468 u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3042,Z6130,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4307 u84 84),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5200 u79 79) u84 84) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),(R Z5598 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3260,(R (R Z6506 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R Z748 u16 16),Z4461,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1789,(R (R Z5277 u79 79) u103 103),Z1789,Z1789⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z5718 u96 96),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3546,(R (R (R Z6651 u44 44) u64 64) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z1114,(R Z4590 u103 103),Z1114,Z1114⟩,⟨Z1967,(R (R Z5363 u84 84) u96 96),Z1967,Z1967⟩,⟨(R u113 Z2928 113),(R Z5854 u112 112),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3823,(R (R Z7265 u44 44) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4226 u79 79),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1401,(R Z5112 u78 78),Z1401,Z1401⟩,⟨(R u109 Z2314 109),(R Z5521 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z6206 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z465,(R Z4338 u103 103),Z465,Z465⟩,⟨Z1553,(R Z5221 u79 79),Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z5622,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,Z6548,Z3327,Z3327⟩⟩,⟨⟨Z926,(R Z4496 u112 112),Z926,Z926⟩,⟨Z1828,(R (R Z5298 u79 79) u112 112),Z1828,Z1828⟩,⟨(R u56 Z2750 56),(R Z5737 u96 96),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3615,Z6694,Z3615,Z3615⟩⟩,⟨⟨Z1160,Z4651,Z1160,Z1160⟩,⟨Z1998,(R Z5383 u84 84),Z1998,Z1998⟩,⟨Z2967,Z5986,Z2967,Z2967⟩,⟨Z3873,(R (R Z7550 u44 44) u108 108),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31722 ok31722)
