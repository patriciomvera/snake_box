import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s36578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577896665) (lf 8560226090190170095654) (lf 57349)) (node (lf 156134677839884) (lf 1080969474624847936) (lf 156134677839884) (lf 156134677839884)) (node (lf 1007667) (lf 8265060178308352278580) (lf 1007667) (lf 1007667)) (node (lf 9076798002144061472918) (lf 8560081958509419560968) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1122313) (lf 3359007) (lf 1099008060041363564) (lf 1122313)) (node (lf 7181033515) (lf 7527082309176361648144) (lf 7181033515) (lf 7181033515)) (node (lf 1663171) (lf 792718755695558664) (lf 1663171) (lf 1663171)) (node (lf 123709958095064) (lf 8707655913298387664908) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 96217938911367) (lf 3277145) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 105563317338136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311039013001) (lf 12349300792) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 8560027923010472411158) (lf 16040911015) (lf 16040911015))) (node (node (lf 30238247673863) (lf 864780748853870616) (lf 30238247673863) (lf 30238247673863)) (node (lf 134702591025317) (lf 8855247897879028072492) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192777) (lf 972891879123910736) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 134154378182736) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1335435) (lf 15906611389) (lf 8560226095687728234544) (lf 1335435)) (node (lf 1400995) (lf 1080976068271767619) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 7896125297933001785398) (lf 4362575917) (lf 4362575917)) (node (lf 119311441666201) (lf 891787501600555016) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 900803497552822404) (lf 3440941) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90673421238059478307651596) (lf 109960827043856) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027736542807803314182) (lf 747682759690207244) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892581) (lf 91268994875406) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605750796) (lf 3211625) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 7379472335485979164702) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679437) (lf 828752499644497956) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 114360215797796) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488007) (lf 864780749256523806) (lf 100615985488007) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 7896125292435443646508) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206673) (lf 78074452492296) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107241) (lf 6494001601647080685604) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 7674737355146901635140) (lf 9463472261)) (node (lf 100617059360903) (lf 5829855753602429288464) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 8265105220901695832128) (lf 4228309023) (lf 4228309023)) (node (lf 1827019) (lf 8559955859918876213260) (lf 1827019) (lf 1827019))) (node (node (lf 5167751181) (lf 3350935) (lf 5167751181) (lf 5167751181)) (node (lf 8707709976289488486564) (lf 6715389545532692463640) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852103) (lf 828747553117241358) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 101165002326036) (lf 7852597349) (lf 7852597349))) (node (node (lf 936845489248239752) (lf 3252619) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132503030833297) (lf 8264961087021922041886) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306155323533) (lf 1071947981182058534) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726061) (lf 11141120038) (lf 15906726061) (lf 15906726061))) (node (node (lf 48932092846103) (lf 1080958479508570156) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 7527136368864564609070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852466245) (lf 91268592222216) (lf 7852466245) (lf 7852466245)) (node (lf 7986913395) (lf 7969876235535350530084) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617368583) (lf 3408145) (lf 936857582734803014) (lf 2617368583)) (node (lf 7046750217) (lf 86871082516496) (lf 7046750217) (lf 7046750217)) (node (lf 11806492703664571351088) (lf 117661435084876) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1827031) (lf 6493992581253686394892) (lf 1827031) (lf 1827031))) (node (node (lf 25840603750411) (lf 3260743) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015240155303) (lf 7527082313574408159256) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135164195684672269221896) (lf 10403102742) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 9076536755975767752724) (lf 15369543845) (lf 15369543845))) (node (node (lf 172037) (lf 819744752043212816) (lf 172037) (lf 172037)) (node (lf 1482805) (lf 8855401012569777553438) (lf 1482805) (lf 1482805)) (node (lf 13624729743) (lf 1044936279022436408) (lf 13624729743) (lf 13624729743)) (node (lf 1648379043718676526) (lf 12349079608) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 119307280490633) (lf 900818892459933748) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 131953073193006) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038939215151126) (lf 7969732104954111623176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 9003074047650059616292) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 286739) (lf 16577667257) (lf 1044926381605847078) (lf 286739)) (node (lf 1288081174635470870) (lf 918844280247222307) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1548467) (lf 117659824472116) (lf 1548467) (lf 1548467)) (node (lf 5973401673) (lf 7674674271766769500168) (lf 5973401673) (lf 5973401673))) (node (node (lf 4899151881) (lf 3522847) (lf 4899151881) (lf 4899151881)) (node (lf 11745452171) (lf 7527091316375616405520) (lf 11745452171) (lf 11745452171)) (node (lf 97926681079912863791333380) (lf 936833943771676680) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 7969876222341210996748) (lf 843877) (lf 843877))) (node (node (lf 1187857) (lf 3539291) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 109961363914776) (lf 35737416622125) (lf 35737416622125)) (node (lf 7969930299079227113608) (lf 14496784472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 7305739397988488773654) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84023517546404981246148614) (lf 918817891968114712) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 8855256905078282829868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078755400) (lf 1044953871208480856) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856716849) (lf 135254426697816) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 7158066364012550996100) (lf 15839494332) (lf 8707836077074692112432) (lf 7158066364012550996100)) (node (lf 6778363941) (lf 13691805772) (lf 6778363941) (lf 6778363941)) (node (lf 499757) (lf 117659958689846) (lf 499757) (lf 499757)) (node (lf 14564270233) (lf 8560262102494514708488) (lf 14564270233) (lf 14564270233))) (node (node (lf 1006739467) (lf 3408175) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 112159850332176) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503794375) (lf 891797947766325260) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 135249460641806) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015049) (lf 3309933) (lf 97316511015049) (lf 97316511015049)) (node (lf 7583834161) (lf 94568603549726) (lf 7583834161) (lf 7583834161)) (node (lf 44535388872717) (lf 1044925283906158628) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 130852890460196) (lf 16040943787) (lf 16040943787))) (node (node (lf 6715326495144419672198) (lf 1080971123556745246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 8855401020266358947884) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353741) (lf 7231790284410349322248) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 8560036937906308562980) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 7969930296323065118788) (lf 10000375941)) (node (lf 1035923583015338118) (lf 6715299469142098378768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575583) (lf 123158187999296) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 91268860657676) (lf 1663131) (lf 1663131))) (node (node (lf 95117487743109) (lf 3473729) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 8264916047727113371672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933166964745) (lf 10403086356) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 118757188632596) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 7527136360068471586846) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8117504253868195217548) (lf 882802294390292528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 118759067680816) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48932092846089) (lf 13087637548) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655861) (lf 105564793733166) (lf 3825655861) (lf 3825655861)) (node (lf 1531287650886631492) (lf 108860778528776) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 16577880243) (lf 9076680879959936892964) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4765048839) (lf 3522833) (lf 8707836094666878156880) (lf 4765048839)) (node (lf 3825508361) (lf 7527046280379342618640) (lf 3825508361) (lf 3825508361)) (node (lf 869299194305118384) (lf 8855446079352376918102) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 70925010329689) (lf 8560027917512914272268) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 87420906365067) (lf 3391821) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221903) (lf 98966247473176) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035271) (lf 828747553654112278) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 8560181044298291658772) (lf 7047274567) (lf 7047274567))) (node (node (lf 810731505810817156) (lf 918841536031588368) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864341) (lf 6715398563727063498796) (lf 64325255864341) (lf 64325255864341)) (node (lf 999913480043151502) (lf 891820488761327684) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194343) (lf 127556503011396) (lf 16175194343) (lf 16175194343))) (node (node (lf 972878684850667668) (lf 12080144436) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953526453) (lf 100067638165556) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415303) (lf 6789149491433807593480) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684411689229533238) (lf 7969786164642314584102) (lf 1684411689229533238) (lf 1684411689229533238))))) (node (node (node (node (lf 1204357) (lf 15638143161) (lf 7305793455477668479024) (lf 1204357)) (node (lf 999886538786652302) (lf 1008916278633300040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564843) (lf 7379562420672666271798) (lf 1564843) (lf 1564843)) (node (lf 6510288969) (lf 7305793433487435923464) (lf 6510288969) (lf 6510288969))) (node (node (lf 110511187370119) (lf 3326245) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 7527136352371890192400) (lf 1417261) (lf 1417261)) (node (lf 1026932878649893058) (lf 1098963530357309448) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 827427) (lf 8707800028486463782924) (lf 827427) (lf 827427))) (node (node (lf 26939175854089) (lf 3440993) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 8855401009271242670104) (lf 3288719377) (lf 3288719377)) (node (lf 8560262142083443753096) (lf 16375832692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145191) (lf 8560172038198548529174) (lf 16175145191) (lf 16175145191))) (node (node (lf 87421443301511) (lf 1008913529116033048) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 7896071249239915102252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 1071984265065775208) (lf 14027432137) (lf 14027432137)) (node (lf 70926084186193) (lf 15570305128) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 2483101701) (lf 211114890494016) (lf 8560172056890246201400) (lf 2483101701)) (node (lf 125905692565637) (lf 14362894422) (lf 125905692565637) (lf 125905692565637)) (node (lf 12685058221) (lf 7896107289032050409536) (lf 12685058221) (lf 12685058221)) (node (lf 1007711) (lf 972852294893371400) (lf 1007711) (lf 1007711))) (node (node (lf 11476787339) (lf 3391797) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 6346391613663047041048) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430036103) (lf 1071941932861472780) (lf 14430036103) (lf 14430036103)) (node (lf 1892515) (lf 6789140487533087719438) (lf 1892515) (lf 1892515))) (node (node (lf 114908697043081) (lf 3244399) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751783085) (lf 95668115193886) (lf 106114751783085) (lf 106114751783085)) (node (lf 12248998395249496195084) (lf 90170356400164) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13429734148749317144620) (lf 96768163708966) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7896026205551489900678) (lf 783720904101576748) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 131952938975276) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353681) (lf 8559955857719852957704) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 8560081973902582349860) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13221666949) (lf 3178765) (lf 8560262135479863541828) (lf 13221666949)) (node (lf 3825524773) (lf 7895891089861657165840) (lf 3825524773) (lf 3825524773)) (node (lf 864796144030826654) (lf 112163608428616) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810637) (lf 108861046964236) (lf 1810637) (lf 1810637))) (node (node (lf 774698310208405636) (lf 3178821) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060967) (lf 6715398552731947221016) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120437257) (lf 792718756500865044) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 105563719991326) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1071953478740197424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 135251742343216) (lf 15906676941) (lf 15906676941))) (node (node (lf 10330573028832560971784) (lf 1080971124630487086) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655833) (lf 109962840309806) (lf 3825655833) (lf 3825655833)) (node (lf 1531287650886516756) (lf 134149546344456) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 7852679221) (lf 891802894763343908) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 8781695128555888640080) (lf 13355786375)) (node (lf 7046897713) (lf 94567664025616) (lf 7046897713) (lf 7046897713)) (node (lf 106115490054320) (lf 108862054031430) (lf 106115490054320) (lf 106115490054320)) (node (lf 1585320401457315920) (lf 6494001588452941152268) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 96216999387271) (lf 3211601) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 7896026202248525037592) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147913) (lf 972862741730230294) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 90170020102166) (lf 7986798663) (lf 7986798663))) (node (node (lf 98966046916740) (lf 1080953530431176720) (lf 98966046916740) (lf 98966046916740)) (node (lf 93091568025198314593337364) (lf 8264925065921484406828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978770662473870) (lf 1071964473856475204) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 114362497499206) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302683) (lf 1008906383028650038) (lf 1302683) (lf 1302683)) (node (lf 516157) (lf 8855301945472603127860) (lf 516157) (lf 516157)) (node (lf 118211661586583) (lf 7969741112153366380552) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 7674674288259443916838) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1204359) (lf 1108019664322756792) (lf 882802292578353200) (lf 1204359)) (node (lf 303139) (lf 13422362691) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 105565330604086) (lf 1400987) (lf 1400987)) (node (lf 12691792317210438467608) (lf 882780302345797640) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 110511187435657) (lf 3424553) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 7527172381168909221904) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026932878448541828) (lf 698140415009931276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843811) (lf 1044912087954685964) (lf 843811) (lf 843811))) (node (node (lf 44531361882121) (lf 3539297) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695688721) (lf 6420241643651337650206) (lf 62125695688721) (lf 62125695688721)) (node (lf 13758980235) (lf 747687708499165220) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 96768029491236) (lf 15638241481) (lf 15638241481))) (node (node (lf 118207768879239) (lf 10201096216) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 7527172396562072010796) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 5460866824533992112136) (lf 15101206729) (lf 15101206729)) (node (lf 62129454063665) (lf 15972958318) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 4630618117) (lf 3227907) (lf 8560262128882793775160) (lf 4630618117)) (node (lf 1026919682161262724) (lf 16107044899) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592311) (lf 7896125303430559924288) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 6051198665889813790732) (lf 1810643) (lf 1810643))) (node (node (lf 3020038157) (lf 3359035) (lf 3020038157) (lf 3020038157)) (node (lf 103915460010125) (lf 7526983234382605828120) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120453701) (lf 10403037198) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 82473304375316) (lf 1990851) (lf 1990851))) (node (node (lf 936828446616682632) (lf 3178869) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 132504104607919) (lf 98966650126366) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912724082885) (lf 891803996086911014) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177963) (lf 118758396592166) (lf 16175177963) (lf 16175177963))) (node (node (lf 31337759301653) (lf 918828892922937388) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 8264961095818015064110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 7305586267904576503816) (lf 16309215443) (lf 16309215443)) (node (lf 8892402629997261095088) (lf 8560118002699601379364) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1543577607) (lf 3162383) (lf 1062957272789778500) (lf 1543577607)) (node (lf 3288653833) (lf 6641539514444890226704) (lf 3288653833) (lf 3288653833)) (node (lf 11806208975238779568176) (lf 123158724870216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054815) (lf 129751768203276) (lf 6376054815) (lf 6376054815))) (node (node (lf 918828891447050372) (lf 3342661) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 8855220865286147522584) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57730333810761) (lf 972862741596012564) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676933) (lf 6789140490831622602772) (lf 15906676933) (lf 15906676933))) (node (node (lf 3556974613) (lf 774708755769425936) (lf 3556974613) (lf 3556974613)) (node (lf 16308936883) (lf 109961766567966) (lf 16308936883) (lf 16308936883)) (node (lf 16040730823) (lf 891813891691561016) (lf 16040730823) (lf 16040730823)) (node (lf 1957999) (lf 114361557975096) (lf 1957999) (lf 1957999))) (node (node (lf 101715094462601) (lf 13087653934) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543129) (lf 8855401021365870575662) (lf 4362543129) (lf 4362543129)) (node (lf 65426915254295) (lf 6493992579054663139336) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662517) (lf 972867688056160292) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11208417415) (lf 3440925) (lf 8781695132953935151192) (lf 11208417415)) (node (lf 10920940896786848186376) (lf 8855220860888101011472) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 614467) (lf 698140414741495816) (lf 614467) (lf 614467)) (node (lf 123710025179345) (lf 6789194529629104635916) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11745239183) (lf 3539285) (lf 11745239183) (lf 11745239183)) (node (lf 7010555477762724118670) (lf 7527136356769936703512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906181) (lf 11007123492) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 108861718052886) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238247673875) (lf 13087408144) (lf 30238247673875) (lf 30238247673875)) (node (lf 99517816152213) (lf 7379508371979579588652) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535388905489) (lf 936857584546742342) (lf 44535388905489) (lf 44535388905489)) (node (lf 70926084202605) (lf 13288603718) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 156134677839884) (lf 900825489529700416) (lf 156134677839884) (lf 156134677839884)) (node (lf 516147) (lf 8265042163909842763828) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 7231916385199915925512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 8560172046994641551398) (lf 16577650871) (lf 16577650871)))))) (node (node (node (node (node (lf 155653) (lf 16577896633) (lf 8707800042780114944038) (lf 155653)) (node (lf 1302559) (lf 12886237248) (lf 1302559) (lf 1302559)) (node (lf 1007659) (lf 8855355988668131672116) (lf 1007659) (lf 1007659)) (node (lf 9076798001593970114710) (lf 792708309798223880) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1677860873) (lf 3408159) (lf 1677860873) (lf 1677860873)) (node (lf 11745468587) (lf 8264952072126085890064) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 828747552714588168) (lf 1728707) (lf 1728707)) (node (lf 123709958095056) (lf 792710508821479436) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10671480967) (lf 3359067) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 7527172385566955733016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 13154607172) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 8781388851895389683734) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447000599) (lf 900809545872900120) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025301) (lf 98967589650476) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750363153) (lf 1044949473161969744) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913457) (lf 135253889826896) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1597579) (lf 16376496348) (lf 8707800048277673082928) (lf 1597579)) (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 532541) (lf 8265060179407863906358) (lf 532541) (lf 532541)) (node (lf 14564384921) (lf 7969930263337716285448) (lf 14564384921) (lf 14564384921))) (node (node (lf 900803498022609030) (lf 3457325) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90673421238057828838834188) (lf 7896125277042280857616) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821732469624815622) (lf 792718755963994124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 96766553096206) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457605734408) (lf 3228009) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 62126769446957) (lf 7527046288075924013086) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921925) (lf 882795697320525860) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 118758262374436) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532423) (lf 900806791724818462) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 8265060173910305767468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948497) (lf 81372987424776) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107217) (lf 6789149506826970382372) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 7969885260326791331908) (lf 10000343173)) (node (lf 127005875364007) (lf 6346364587667236257808) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228243487) (lf 8855401031261475225664) (lf 4228243487) (lf 4228243487)) (node (lf 1826971) (lf 82472767504396) (lf 1826971) (lf 1826971))) (node (node (lf 81000834017446539126980612) (lf 3375425) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 7084324427007554584600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874311) (lf 882790748645785614) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 107762072190996) (lf 7047258181) (lf 7047258181))) (node (node (lf 1204243) (lf 3277175) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 8855256897381701435422) (lf 132504104607889) (lf 132504104607889)) (node (lf 130306960629957) (lf 1107976778201088038) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 101166881374256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759285257) (lf 1080971124496269356) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 7896071250339426730030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973254165) (lf 96766150443016) (lf 5973254165) (lf 5973254165)) (node (lf 16577896691) (lf 8560172045895129923620) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764852231) (lf 3440913) (lf 972886379753832518) (lf 4764852231)) (node (lf 3825606693) (lf 6420241635954756255760) (lf 3825606693) (lf 3825606693)) (node (lf 106115691389105) (lf 8855446073854818779212) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 6789140486433576091660) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961376916589078724614) (lf 3293511) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318524477583) (lf 7896017195049270280216) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502125765) (lf 738675561106538518) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 738671711339446292) (lf 1892455) (lf 1892455))) (node (node (lf 434197) (lf 864780748316999696) (lf 434197) (lf 434197)) (node (lf 31339638579237) (lf 117658348077086) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966907023) (lf 1071957876786708536) (lf 14966907023) (lf 14966907023)) (node (lf 1648378493627318318) (lf 108864805060676) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 119309428007049) (lf 963877534721294388) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526455) (lf 7084369478396991160372) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748167) (lf 8560027915313891016712) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 6789194543922755797030) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443580633) (lf 7305739412282139934768) (lf 77978150488493595035746308)) (node (lf 1288081174635470862) (lf 918844288233209928) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1548459) (lf 8855446060660679245876) (lf 1548459) (lf 1548459)) (node (lf 5973401625) (lf 7969822176946659196936) (lf 5973401625) (lf 5973401625))) (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 8264961079325340647440) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 972862740790706184) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 8707745985290935238668) (lf 876645) (lf 876645))) (node (node (lf 9346855575561) (lf 3318163) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365777) (lf 7896125281440327368728) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560226109437932765320) (lf 15570526312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 7674674279463350894614) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546408279781031942) (lf 918841536568459288) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759972) (lf 100067101294636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396644407632368042000) (lf 1071975468972752984) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 70926084186217) (lf 14496563288) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 1089541) (lf 134156258083004) (lf 972874285125926960) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 1008923977362178134) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 123157516910646) (lf 12953559221) (lf 12953559221)) (node (lf 1008925627905540248) (lf 8707836055084459556872) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 2885787659) (lf 3506479) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 117657408552976) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490512007) (lf 936833944040112140) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 9530507278) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059465) (lf 3342701) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583703057) (lf 7084333437505344225310) (lf 7583703057) (lf 7583703057)) (node (lf 59928820162573) (lf 1071946881670430756) (lf 59928820162573) (lf 59928820162573)) (node (lf 1071986469458493610) (lf 134151425392676) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7895918115861830975622) (lf 10940039198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 117659287601196) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178579089) (lf 7305577260705321746440) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 747687706687225892) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 8560226106682844512324) (lf 11074117765)) (node (lf 1035927981061849222) (lf 7084234350616960499728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819292335) (lf 131954281152576) (lf 12819292335) (lf 12819292335)) (node (lf 999920077649821850) (lf 96766418878476) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 112709673787525) (lf 3506497) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 8855211858086892765208) (lf 1433647) (lf 1433647)) (node (lf 57729259986953) (lf 9933119508) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 127553281785876) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 7896071241543333707806) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8707800064226900869260) (lf 891809493645049904) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177933) (lf 127555160834096) (lf 16175177933) (lf 16175177933))) (node (node (lf 10330428896601853558792) (lf 864786796906020910) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 7527172397661583638574) (lf 31339772813337) (lf 31339772813337)) (node (lf 1531272257321074708) (lf 114358336749576) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16309182643) (lf 882795695508586532) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 9597689991) (lf 3162391) (lf 8781623070961850581072) (lf 9597689991)) (node (lf 7046897701) (lf 7895981161854204739600) (lf 7046897701) (lf 7046897701)) (node (lf 106115624304824) (lf 123159664394326) (lf 106115624304824) (lf 106115624304824)) (node (lf 70925010329681) (lf 8707601870102859120652) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 96216999387275) (lf 3440973) (lf 96216999387275) (lf 96216999387275)) (node (lf 96218744414351) (lf 7084369463003828371480) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614601) (lf 882790749182656534) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 7969930269934786052116) (lf 7047274535) (lf 7047274535))) (node (node (lf 83572884127876) (lf 963877532305375248) (lf 83572884127876) (lf 83572884127876)) (node (lf 64324987297813) (lf 7084333445201925619756) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071971074081079438) (lf 936856485035114564) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507192058031) (lf 134153572876356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7969822186296669536392) (lf 13087703092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416622745) (lf 7379562419573154644020) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 7231871349203642138632) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798700558169410289718) (lf 8560081975002093977638) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1335429) (lf 135256306680024) (lf 7969876242132420296752) (lf 1335429)) (node (lf 999903581552459926) (lf 1008916280780783688) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564827) (lf 7527136373262611120182) (lf 1564827) (lf 1564827)) (node (lf 6510288921) (lf 7674728314962298044424) (lf 6510288921) (lf 6510288921))) (node (node (lf 84122371432581) (lf 3211559) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 8265006115321614434320) (lf 26941055082509) (lf 26941055082509)) (node (lf 918844288368394372) (lf 1107970729612066824) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 876647) (lf 936825696897597452) (lf 876647) (lf 876647))) (node (node (lf 44531361898505) (lf 3473761) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703087) (lf 117657945423896) (lf 7583703087) (lf 7583703087)) (node (lf 1663051) (lf 16510050422) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 8560226081394077073430) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 100615985504407) (lf 1080947480969371672) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 8265006130714777223212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 1108013062084804712) (lf 15101206733) (lf 15101206733)) (node (lf 62129722499121) (lf 135255768875116) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 882806690624864312) (lf 4630585349)) (node (lf 810742502000967812) (lf 15033720928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1548469) (lf 8265042170506912530496) (lf 1548469) (lf 1548469)) (node (lf 680011) (lf 1044909888931430408) (lf 680011) (lf 680011))) (node (node (lf 7453250302387237781643) (lf 3424565) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 6641539518842936737816) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503777927) (lf 1107970729880502284) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 7231862345302922264590) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559501) (lf 3285391) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524526737) (lf 7084360459103108497438) (lf 97318524526737) (lf 97318524526737)) (node (lf 12249124497688531386380) (lf 792724804284579878) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 110016382146554406048989228) (lf 101166210285606) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551422750854) (lf 810742494416699427) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 8264952088618760306734) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609772716176) (lf 9002677715489687502856) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 792723702961012772) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13221798021) (lf 3195149) (lf 8707836088069808390212) (lf 13221798021)) (node (lf 2617548809) (lf 8855121781696298680336) (lf 2617548809) (lf 2617548809)) (node (lf 1581121) (lf 8265105225299742343240) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 114358605185036) (lf 1826911) (lf 1826911))) (node (node (lf 918813498284261508) (lf 3195205) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026184060943) (lf 7084333434206809341976) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745221) (lf 828747553519894548) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 135249863294996) (lf 15638241477) (lf 15638241477))) (node (node (lf 1220629) (lf 3178881) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 7527172388865490616350) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027415751) (lf 1098975076504469552) (lf 14027415751) (lf 14027415751)) (node (lf 15906676909) (lf 11812208688) (lf 15906676909) (lf 15906676909))) (node (node (lf 84122774184073) (lf 11677319203) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543157) (lf 8265060175009817395246) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 135249057988616) (lf 1761367) (lf 1761367)) (node (lf 1675403390463279156) (lf 8560262117887677497380) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 8781713142954398154832) (lf 10134610055)) (node (lf 7046832137) (lf 7084333429808762830864) (lf 7046832137) (lf 7046832137)) (node (lf 1597507) (lf 698134917183275016) (lf 1597507) (lf 1597507)) (node (lf 1585337444088922200) (lf 6789149493632830849036) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 9731956871) (lf 3244369) (lf 9731956871) (lf 9731956871)) (node (lf 131404458746023) (lf 8264961083723387158552) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311039013061) (lf 1044920335768289302) (lf 119311039013061) (lf 119311039013061)) (node (lf 6912794663) (lf 96767089967126) (lf 6912794663) (lf 6912794663))) (node (node (lf 98966248267908) (lf 1080971122617221136) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568025196665124454420) (lf 8855220876281263800364) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 1098986071620747332) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 118760544075846) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269907) (lf 12215148598) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 105565196386356) (lf 499763) (lf 499763)) (node (lf 135804116164759) (lf 8560036922513145774088) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 8560118003799113007142) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1335431) (lf 135255501242552) (lf 8560181059691454447664) (lf 1335431)) (node (lf 319523) (lf 13423370312) (lf 319523) (lf 319523)) (node (lf 855787295240175770) (lf 7527172402059630149686) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101272279) (lf 7674737322161552801800) (lf 15101272279) (lf 15101272279))) (node (node (lf 684626317392527492) (lf 3457321) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90671650296583557193433100) (lf 7896107262643771342864) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 10403020812) (lf 1630279) (lf 1630279)) (node (lf 876579) (lf 81373390077966) (lf 876579) (lf 876579))) (node (node (lf 44533509398541) (lf 3195235) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477613) (lf 6641602572536254922782) (lf 4362477613) (lf 4362477613)) (node (lf 1925323) (lf 792723704772952100) (lf 1925323) (lf 1925323)) (node (lf 16175145161) (lf 101166076067876) (lf 16175145161) (lf 16175145161))) (node (node (lf 118209782161559) (lf 13087473688) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 8265042159511796252716) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948553) (lf 76974940848136) (lf 16174948553) (lf 16174948553)) (node (lf 70926083956785) (lf 135256305746036) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 972878683172438072) (lf 2483200005)) (node (lf 1368103) (lf 16107462768) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 8265060184905422045248) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 6789068428839538032652) (lf 1810635) (lf 1810635))) (node (node (lf 5167521805) (lf 3391803) (lf 5167521805) (lf 5167521805)) (node (lf 130304812884133) (lf 7895918115857467949080) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166964805) (lf 738675560569667598) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 7674521155976508391444) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7674638247921714299016) (lf 3195253) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030849681) (lf 7084369466302363254814) (lf 132503030849681) (lf 132503030849681)) (node (lf 112713566560397) (lf 936839992360697894) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 127554489745446) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 48929945346069) (lf 918841537910636588) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 8855256906177794457646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 7674521149379438624776) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 9002839860469435924516) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 2617319431) (lf 3211535) (lf 7969930297422576746566) (lf 2617319431)) (node (lf 7046832167) (lf 7084261372214724771856) (lf 7046832167) (lf 7046832167)) (node (lf 11806492703664705601592) (lf 131954818023496) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101321431) (lf 130851279847436) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828891648401540) (lf 3162439) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169870) (lf 95667712540696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933703852041) (lf 1044920335634071572) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676901) (lf 7969732111551181389844) (lf 15906676901) (lf 15906676901))) (node (node (lf 204821) (lf 878296495001272336) (lf 204821) (lf 204821)) (node (lf 12282388627) (lf 7896125284738862252062) (lf 12282388627) (lf 12282388627)) (node (lf 14027382927) (lf 936849887965347896) (lf 14027382927) (lf 14027382927)) (node (lf 1648379043718709350) (lf 127555697705016) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 119307280507017) (lf 819754099167117364) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719541) (lf 117659421818926) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 6789140484234552836104) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007269) (lf 8781695104366632828964) (lf 2007269) (lf 2007269)))) (node (node (node (lf 13355901063) (lf 3473693) (lf 1044953869396541528) (lf 13355901063)) (node (lf 1400875) (lf 95667175669776) (lf 1400875) (lf 1400875)) (node (lf 680003) (lf 10402988040) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 7674638245168773726220) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 96217938911371) (lf 3359063) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 7896071238244798824472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502109321) (lf 11141341222) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 135249997512726) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830433718291) (lf 878296495538143256) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702322573477) (lf 7527082324569524437036) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 972886381565771846) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 118761215164496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 19059081228) (lf 918839888039215168) (lf 19059081228) (lf 19059081228)) (node (lf 516139) (lf 8855337974269622157364) (lf 516139) (lf 516139)) (node (lf 8191327264458147414166) (lf 7305703361494888349704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805189939383) (lf 882796795020214310) (lf 135805189939383) (lf 135805189939383)))))) (node (node (node (node (node (lf 90119) (lf 16577798361) (lf 8560262118987189125158) (lf 90119)) (node (lf 1288063580368977934) (lf 12885450816) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 11585104751533025017898) (lf 112162266251316) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1777753) (lf 7231952413996934955016) (lf 1777753) (lf 1777753))) (node (node (lf 40133852274697) (lf 3440927) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234443) (lf 98965710602256) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 882790748243132424) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 828739305840508940) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 11745353871) (lf 3391835) (lf 11745353871) (lf 11745353871)) (node (lf 1450033) (lf 7896107267041817853976) (lf 1450033) (lf 1450033)) (node (lf 128107668906121) (lf 13288824902) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 7674593214670058078230) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447049751) (lf 900803493190197272) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996881045) (lf 7084369473998944649260) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843385361) (lf 1107999867945271376) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084202577) (lf 13959692368) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 1335443) (lf 16376496316) (lf 936845488106897456) (lf 1335443)) (node (lf 1351717) (lf 13691543628) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 112162400469046) (lf 4094074925) (lf 4094074925)) (node (lf 15101272265) (lf 8560226073697495678984) (lf 15101272265) (lf 15101272265))) (node (node (lf 900803498022609028) (lf 3506477) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90673421238059478307602444) (lf 8265060158517142978576) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027736550504384708614) (lf 828747552983023628) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990885) (lf 114358739402766) (lf 1990885) (lf 1990885))) (node (node (lf 79724190736521) (lf 3309929) (lf 79724190736521) (lf 79724190736521)) (node (lf 62125695672337) (lf 8264916051025648255006) (lf 62125695672337) (lf 62125695672337)) (node (lf 42336231399437) (lf 891802896575283236) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 127554355527716) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782210711) (lf 900806791725080606) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 8855355984270085161004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579145) (lf 6051198663690790535176) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107185) (lf 7231871364596804927524) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 8560181070686570725444) (lf 11074084997)) (node (lf 819750800901554310) (lf 6420151563962208682000) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575607) (lf 117660629778496) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 6051207673089068548108) (lf 1728715) (lf 1728715))) (node (node (lf 95117487743115) (lf 3408193) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 7527046284777389129752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453641) (lf 1044920335231418382) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 108861583835156) (lf 7047258149) (lf 7047258149))) (node (node (lf 1543675923) (lf 3309943) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 100066161770526) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886822541) (lf 91269868027942) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177957) (lf 107763951239216) (lf 16175177957) (lf 16175177957))) (node (node (lf 48929945329673) (lf 11544059948) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515577) (lf 8265006131814288850990) (lf 1515577) (lf 1515577)) (node (lf 7852466197) (lf 101164197019656) (lf 7852466197) (lf 7852466197)) (node (lf 16443662547) (lf 8707745998485074772004) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617434119) (lf 3457297) (lf 1098987169320435782) (lf 2617434119)) (node (lf 3288637449) (lf 6641602564839673528336) (lf 3288637449) (lf 3288637449)) (node (lf 106115557171377) (lf 123158993305676) (lf 106115557171377) (lf 106115557171377)) (node (lf 1826975) (lf 7231862344203410636812) (lf 1826975) (lf 1826975))) (node (node (lf 9961448974183116652550) (lf 3342663) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 8264952076524132401176) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147973) (lf 747682760361295894) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 7674674278363839266836) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516071190675) (lf 900809545336029200) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140480991253) (lf 123155906297886) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040648847) (lf 1107986673805738040) (lf 16040648847) (lf 16040648847)) (node (lf 16175194347) (lf 114362363281476) (lf 16175194347) (lf 16175194347))) (node (node (lf 828746454143238280) (lf 1008905283517022260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 7527091336166825705524) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 738665114269679624) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684411689229664342) (lf 7231916401692590342182) (lf 1684411689229664342) (lf 1684411689229664342))))) (node (node (node (node (lf 1106053) (lf 16443580601) (lf 7969822198936891752496) (lf 1106053)) (node (lf 105014031999119) (lf 963880277192015939) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548443) (lf 123157382692916) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 8560117987306438590472) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 84122371432583) (lf 3260709) (lf 84122371432583) (lf 84122371432583)) (node (lf 15771984011) (lf 100065222246416) (lf 15771984011) (lf 15771984011)) (node (lf 112713432342661) (lf 1044920334828765192) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 7969885229540465754124) (lf 942181) (lf 942181))) (node (node (lf 26939175854093) (lf 3375457) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695688749) (lf 8855355973274968883224) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560262138234951729288) (lf 15838961772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584161865) (lf 8560117995003019984918) (lf 7584161865) (lf 7584161865))) (node (node (lf 87421443301523) (lf 963877532842246168) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 7379562415175108132908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716465226405969936) (lf 1098997066737025112) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129722695761) (lf 130857453863016) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 872488965) (lf 70926084087873) (lf 7674728341350577111096) (lf 872488965)) (node (lf 99517413499013) (lf 1080981571400237142) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 131953610063926) (lf 12953559213) (lf 12953559213)) (node (lf 778323) (lf 8781623031379431981064) (lf 778323) (lf 778323))) (node (node (lf 5033271307) (lf 3244337) (lf 5033271307) (lf 5033271307)) (node (lf 103915728511141) (lf 123154966773776) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023060679) (lf 972862741059141644) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 6125057700878335901710) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559503) (lf 3162479) (lf 114910844559503) (lf 114910844559503)) (node (lf 62126769446929) (lf 7527055295275178770462) (lf 62126769446929) (lf 62126769446929)) (node (lf 59928551661581) (lf 1098968479434702884) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 135250937036836) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900690) (lf 10603749406) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 8855446056262632734764) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353737) (lf 7674512142180183867400) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 6789194542823244169252) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 8707800059272789360708) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 7379382255796850196496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 7896125307828606435400) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 101164465455116) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552868493) (lf 3522881) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349391) (lf 94568200896536) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933703852101) (lf 738675560972320788) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 129752305074196) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564880016) (lf 8265006123018195828766) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8707854109071898132620) (lf 972874286937866288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177901) (lf 129754184122416) (lf 16175177901) (lf 16175177901))) (node (node (lf 10330573028832560988180) (lf 918829992434565166) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543159) (lf 7896107279136445759534) (lf 4362543159) (lf 4362543159)) (node (lf 1531287650886631444) (lf 118756383326216) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 1108019665060905138) (lf 7969885242734605287460) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 10134560903) (lf 3277079) (lf 972891877311971408) (lf 10134560903)) (node (lf 7046733833) (lf 8264916043329066860560) (lf 7046733833) (lf 7046733833)) (node (lf 106115624304816) (lf 131955757547606) (lf 106115624304816) (lf 106115624304816)) (node (lf 70925010280529) (lf 8781388846397831544844) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 9731956875) (lf 3457357) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971431) (lf 7379517368183718068248) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906183) (lf 891797948437413910) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986864231) (lf 8560226080294565445652) (lf 7986864231) (lf 7986864231))) (node (node (lf 98966248267922) (lf 1008895936393117712) (lf 98966248267922) (lf 98966248267922)) (node (lf 93089501971846011145191444) (lf 7527055302971760164908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071978771065159822) (lf 972885282054144068) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194287) (lf 135253084520516) (lf 16175194287) (lf 16175194287))) (node (node (lf 972878684850667656) (lf 864791188308672547) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526425) (lf 7527136372163099492404) (lf 12953526425) (lf 12953526425)) (node (lf 135804250415255) (lf 7305658325498614562824) (lf 135804250415255) (lf 135804250415255)) (node (lf 1684411688424226870) (lf 792724802472640550) (lf 1684411688424226870) (lf 1684411688424226870))))) (node (node (node (node (lf 1597573) (lf 135256306679992) (lf 8560172052492199690288) (lf 1597573)) (node (lf 999903581552459918) (lf 1080973869248479299) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466539) (lf 8265006136212335362102) (lf 1466539) (lf 1466539)) (node (lf 5973286937) (lf 7969876220142187741192) (lf 5973286937) (lf 5973286937))) (node (node (lf 110510650499205) (lf 3227943) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 8855301925681393827856) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412634141899923931268) (lf 85221279006728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 8560262104693537964044) (lf 942183) (lf 942183))) (node (node (lf 44533509398543) (lf 3490145) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622097) (lf 123155503644696) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679563) (lf 1269888) (lf 1679563) (lf 1679563)) (node (lf 15638257865) (lf 9076843001849941131286) (lf 15638257865) (lf 15638257865))) (node (node (lf 118208171548823) (lf 1080971123154092056) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 8855301941074556616748) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 1108016360619688046) (lf 16174948557) (lf 16174948557)) (node (lf 70926084153425) (lf 15838740588) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 7969930289725995352120) (lf 1409392645)) (node (lf 1026919682631049378) (lf 15033172035) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1548461) (lf 8855337980866691924032) (lf 1548461) (lf 1548461)) (node (lf 1558312547588390986) (lf 78074720927756) (lf 1558312547588390986) (lf 1558312547588390986))) (node (node (lf 1155085) (lf 3359031) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 6715326495137909162008) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 85221547442188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 7305649321597894688782) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559497) (lf 3457393) (lf 114910844559497) (lf 114910844559497)) (node (lf 132503030849709) (lf 7527082316872943042590) (lf 132503030849709) (lf 132503030849709)) (node (lf 12249124496039062568972) (lf 828753601303609382) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13429734148749316948012) (lf 107763280150566) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1253401) (lf 864785697394393132) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 98967723868206) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 82472499068936) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587536) (lf 7231952429390097743908) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1105927) (lf 3244301) (lf 9002983993249698086980) (lf 1105927)) (node (lf 7046750245) (lf 83572547584016) (lf 7046750245) (lf 7046750245)) (node (lf 70922862567473) (lf 8855401035659521736776) (lf 70922862567473) (lf 70922862567473)) (node (lf 6510338135) (lf 118756651761676) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046280383705464964) (lf 3227973) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 7379481339386699038744) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 882790749048438804) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 9933160468) (lf 15638241445) (lf 15638241445))) (node (node (lf 3556941843) (lf 3211649) (lf 3556941843) (lf 3556941843)) (node (lf 12282405043) (lf 7896107270340352737310) (lf 12282405043) (lf 12282405043)) (node (lf 14027415695) (lf 1107982275759226928) (lf 14027415695) (lf 14027415695)) (node (lf 15906480301) (lf 107764488110136) (lf 15906480301) (lf 15906480301))) (node (node (lf 101715094462613) (lf 11678277678) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 8855355985369596788782) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 9127854088) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007283) (lf 8707836070477622345764) (lf 2007283) (lf 2007283)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 1062963869859545168) (lf 11208351879)) (node (lf 7046897673) (lf 7527055287578597376016) (lf 7046897673) (lf 7046897673)) (node (lf 565315) (lf 698136016694919176) (lf 565315) (lf 565315)) (node (lf 1585337444088922192) (lf 7674593209172499939340) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 96217938927759) (lf 3391829) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 100065759117336) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 1071941933532561430) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 101165136543766) (lf 16040927463) (lf 16040927463))) (node (node (lf 1237015) (lf 10939924496) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 95669054717996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750395977) (lf 1107993270875504708) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 127556637229126) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 12214362166) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 7527172400960118521908) (lf 499755) (lf 499755)) (node (lf 135804653068487) (lf 747672313524437000) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 828753599491670054) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1597575) (lf 134155989614776) (lf 891809491833110576) (lf 1597575)) (node (lf 1351843) (lf 963882483530252364) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 7896107283534492270646) (lf 1548349) (lf 1548349)) (node (lf 123709622509721) (lf 7969885227341442498568) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7379382255801213173892) (lf 3375405) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651620) (lf 8265042144118633463824) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504451858498) (lf 9396248588) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 942147) (lf 7674512145478718750734) (lf 942147) (lf 942147))) (node (node (lf 44533509398537) (lf 3309923) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288702993) (lf 6715389548831227346974) (lf 3288702993) (lf 3288702993)) (node (lf 1663115) (lf 792723702625468452) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461640) (lf 107763145932836) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 100615985488019) (lf 774708756708950046) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508503) (lf 8855337969871575646252) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027399313) (lf 6493884492663606050824) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991998988336) (lf 16375611508) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 1044936277210497080) (lf 4630683653)) (node (lf 3691372583) (lf 16107044931) (lf 3691372583) (lf 3691372583)) (node (lf 4362592287) (lf 8855355995265201438784) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 7674512144379207122956) (lf 1810587) (lf 1810587))) (node (node (lf 42334217707533) (lf 3440955) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 86871619387416) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259987013) (lf 747682759824424974) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 90169885884436) (lf 1876069) (lf 1876069))) (node (node (lf 936845489248256140) (lf 3277173) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751766673) (lf 7379517371482252951582) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323589) (lf 972868789379727398) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 130853024677926) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759301641) (lf 963877534184423468) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 100067235512366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1089988771729391762) (lf 8559964864919107715080) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1085498367650955440) (lf 828752499980042276) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 4764803079) (lf 3244303) (lf 8560226107782356140102) (lf 4764803079)) (node (lf 3825524745) (lf 7526983229984559317008) (lf 3825524745) (lf 3825524745)) (node (lf 11806492703664705601584) (lf 8265105227498765598796) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1843423) (lf 135249326424076) (lf 1843423) (lf 1843423))) (node (node (lf 1171471) (lf 3211591) (lf 1171471) (lf 1171471)) (node (lf 97318524510375) (lf 7084360455804573614104) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874249) (lf 1071941933398343700) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 8707601874500905631764) (lf 16443547845) (lf 16443547845))) (node (node (lf 3556974613) (lf 783715955024183312) (lf 3556974613) (lf 3556974613)) (node (lf 16308953267) (lf 8855355976573503766558) (lf 16308953267) (lf 16308953267)) (node (lf 16040845521) (lf 972878684984377400) (lf 16040845521) (lf 16040845521)) (node (lf 13503521126143666995246) (lf 134152767569976) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 119309428007063) (lf 878301994975412276) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 8855446057362144362542) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151174) (lf 7231862342004387381256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 9076843009546522525732) (lf 2007221) (lf 2007221)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 1062968267906056280) (lf 13356032135)) (node (lf 3154485291) (lf 7084360451406527102992) (lf 3154485291) (lf 3154485291)) (node (lf 1614019) (lf 738675560167014408) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 7969786150348663422988) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10671480971) (lf 3408215) (lf 10671480971) (lf 10671480971)) (node (lf 8781442908838841073806) (lf 8265006119719660945432) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595131529) (lf 11812429872) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 10067378198) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650343447) (lf 810737553325326360) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447589) (lf 7896017206044386557996) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395921) (lf 1044943975603830854) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946225) (lf 127557308317776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 19059408916) (lf 1008911880586788928) (lf 19059408916) (lf 19059408916)) (node (lf 1007679) (lf 109963242962996) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061571222) (lf 7674638242969750470664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 891803994274971686) (lf 1112522164304265398) (lf 1112522164304265398)))))) (node (node (node (node (node (lf 155659) (lf 16577798329) (lf 972868787567788070) (lf 155659)) (node (lf 1288081172555022350) (lf 13087801408) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1564861) (lf 8855401024664405458996) (lf 1564861) (lf 1564861)) (node (lf 6510288983) (lf 7305739390291907379208) (lf 6510288983) (lf 6510288983))) (node (node (lf 4899086345) (lf 3473695) (lf 4899086345) (lf 4899086345)) (node (lf 15772000427) (lf 7084369458605781860368) (lf 15772000427) (lf 15772000427)) (node (lf 5167980613) (lf 891797947497889800) (lf 5167980613) (lf 5167980613)) (node (lf 123709823844560) (lf 7305793435686459179020) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 6420178585566483398790) (lf 3490139) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719405) (lf 8265042148516679974936) (lf 3288719405) (lf 3288719405)) (node (lf 8560262142083443769540) (lf 13959913552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 8560036930209727168534) (lf 15503777959) (lf 15503777959))) (node (node (lf 84022336846697872777953286) (lf 900827138058944536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702322458773) (lf 8264961094718503436332) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192721) (lf 114359612211280) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084202545) (lf 127557845188696) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 1597587) (lf 16376365244) (lf 8560262124484747264048) (lf 1597587)) (node (lf 3557138469) (lf 13690830915) (lf 3557138469) (lf 3557138469)) (node (lf 499765) (lf 8265105215404137693238) (lf 499765) (lf 499765)) (node (lf 15101272217) (lf 936823497874341896) (lf 15101272217) (lf 15101272217))) (node (node (lf 1138699) (lf 3359023) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 8855355968876922372112) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430052551) (lf 882790748511567884) (lf 14430052551) (lf 14430052551)) (node (lf 1876163) (lf 127552879132686) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059469) (lf 3195245) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477585) (lf 8855211861385427648542) (lf 4362477585) (lf 4362477585)) (node (lf 59928820162629) (lf 972867689868099620) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 129753378816036) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782145159) (lf 918823944785068062) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 112161729380396) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912724066449) (lf 6789068426640514777096) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192074449) (lf 7969741127546529169444) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 891820486949388356) (lf 13221568645)) (node (lf 1035927981531652258) (lf 6641512492847125954576) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575599) (lf 8855446067257749012544) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 90169349013516) (lf 1728667) (lf 1728667))) (node (node (lf 112709673787531) (lf 3440961) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 7895981166252251250712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745223) (lf 1071941932995690510) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 114359142055956) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 3342711) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880044) (lf 7379562407478526738462) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854109071898132676) (lf 828759098861748272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 108863462883376) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 48932092846101) (lf 11543273516) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558581) (lf 8855301942174068244526) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852302357) (lf 107761266884616) (lf 7852302357) (lf 7852302357)) (node (lf 16577880275) (lf 8781532974780047196196) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4764917767) (lf 3490065) (lf 8560262142076933308496) (lf 4764917767)) (node (lf 7046832165) (lf 7084324422609508073488) (lf 7046832165) (lf 7046832165)) (node (lf 869299194305118384) (lf 131955086458956) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 7969732107153134878732) (lf 1843297) (lf 1843297))) (node (node (lf 9961448981879765196806) (lf 3457353) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 105015240155279) (lf 8855247886883911794712) (lf 105015240155279) (lf 105015240155279)) (node (lf 110514274869385) (lf 792718756635082774) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 7674737328758622568468) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516071190661) (lf 900827137522073616) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864357) (lf 131951999451166) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065159878) (lf 101165472677944) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507192090799) (lf 118760409858116) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 972861642219094152) (lf 12080930868) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288703129) (lf 8264961099116549947444) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610110881991) (lf 6494001586253917896712) (lf 122610110881991) (lf 122610110881991)) (node (lf 1684411689229664310) (lf 7674638259462424887334) (lf 1684411689229664310) (lf 1684411689229664310))))) (node (node (node (node (lf 1138821) (lf 16443449529) (lf 8560118009296671146032) (lf 1138821)) (node (lf 855771350710796430) (lf 963880284506996808) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 131953475846196) (lf 1564851) (lf 1564851)) (node (lf 53332287348761) (lf 828737106817253384) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110510650499207) (lf 3309861) (lf 110510650499207) (lf 110510650499207)) (node (lf 8633859947400709554314) (lf 7379562399781945344016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907571875973) (lf 1071941932593037320) (lf 125907571875973) (lf 125907571875973)) (node (lf 827459) (lf 8560226075896518934540) (lf 827459) (lf 827459))) (node (node (lf 44531361898509) (lf 3408225) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477615) (lf 112160387203096) (lf 4362477615) (lf 4362477615)) (node (lf 8560262142083443769480) (lf 15973179502) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040712) (lf 7674728322658879438870) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118207768879251) (lf 1008895936929988632) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 7527136367765052981292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078722576) (lf 118755846742104) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722695729) (lf 135255500439656) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1409359877) (lf 211114890494048) (lf 7969876246530466807864) (lf 1409359877)) (node (lf 125906229502117) (lf 14362001475) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581245) (lf 7527172407557188288576) (lf 1581245) (lf 1581245)) (node (lf 778315) (lf 9002983960264349253640) (lf 778315) (lf 778315))) (node (node (lf 9597722763) (lf 3162419) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 131951059927056) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503909063) (lf 1044920335097200652) (lf 15503909063) (lf 15503909063)) (node (lf 1892547) (lf 6493992582353198022670) (lf 1892547) (lf 1892547))) (node (node (lf 97316510998665) (lf 3211631) (lf 97316510998665) (lf 97316510998665)) (node (lf 91882494649641645491191824) (lf 8855220868584682405918) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12249124497688531386436) (lf 1107975678689460260) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129722466349) (lf 11006902308) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026202252887867526) (lf 13087522846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178546321) (lf 7969660047360073564168) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856689) (lf 7969786163542802956324) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 936856483223175236) (lf 11074183301)) (node (lf 3288653861) (lf 7526956208386795044880) (lf 3288653861) (lf 3288653861)) (node (lf 12819226783) (lf 8855355999663247949896) (lf 12819226783) (lf 12819226783)) (node (lf 1843421) (lf 107761535320076) (lf 1843421) (lf 1843421))) (node (node (lf 112711552835717) (lf 3547567) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189316623) (lf 6641611576436974796824) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874309) (lf 747682760227078164) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 130851816718356) (lf 15906709733) (lf 15906709733))) (node (node (lf 14161436819) (lf 3416479) (lf 14161436819) (lf 14161436819)) (node (lf 1080969475564863632) (lf 8855301933377975222302) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8707854107422429315212) (lf 1044931880975925296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 134152230699056) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573028832560988168) (lf 1080959575597105187) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 8265042160611307880494) (lf 35737953558553) (lf 35737953558553)) (node (lf 1531287650483863572) (lf 127552476479496) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2007157) (lf 8560181053094384680996) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208302727) (lf 3326231) (lf 8707908152260916215888) (lf 11208302727)) (node (lf 3825606665) (lf 8855211853688846254096) (lf 3825606665) (lf 3825606665)) (node (lf 106115624272048) (lf 131956428636256) (lf 106115624272048) (lf 106115624272048)) (node (lf 12987084341976450662480) (lf 9076536751577721241612) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 87420906365063) (lf 3178833) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 7527091320773662916632) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502125705) (lf 936833944711200790) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 972858891963138068) (lf 7449927751) (lf 7449927751))) (node (node (lf 810731505810817156) (lf 1008913528579162128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 7895990184446622285868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071978771065127054) (lf 1044942876092203076) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040943791) (lf 13154385988) (lf 16040943791) (lf 16040943791))) (node (node (lf 972878684850651272) (lf 864791194952532022) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992472) (lf 8265006135112823734324) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116164807) (lf 7674593206973476683784) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798700558169410289718) (lf 7231952430489609371686) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1138823) (lf 135256306548920) (lf 8707746005082144538672) (lf 1138823)) (node (lf 8191210140077751713934) (lf 1080973874818842696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466523) (lf 8855301946572114755638) (lf 1466523) (lf 1466523)) (node (lf 53332287234073) (lf 8560172030501967134728) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 110511187370117) (lf 3326247) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 105562780467216) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026930679425286276) (lf 698139315498287116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843843) (lf 972854493916626956) (lf 843843) (lf 843843))) (node (node (lf 26939175837705) (lf 3514795) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446959) (lf 131951596797976) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772262603) (lf 1048699) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 91270471270436) (lf 16175145189) (lf 16175145189))) (node (node (lf 100615582834823) (lf 10200834072) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772796967) (lf 105564659515436) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432081) (lf 135250333139062) (lf 14027432081) (lf 14027432081)) (node (lf 70926084153393) (lf 135255903092846) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 8560226100085774745656) (lf 2483134469)) (node (lf 1026915284114751620) (lf 15033983072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 81373255860236) (lf 1827037) (lf 1827037))) (node (node (lf 3020005387) (lf 3424567) (lf 3020005387) (lf 3020005387)) (node (lf 130304007577741) (lf 7379409281792660979736) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 698140415144149006) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 8560027918612425900046) (lf 1925283) (lf 1925283))) (node (node (lf 792713258540826760) (lf 3482023) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783057) (lf 8264952079822667284510) (lf 106114751783057) (lf 106114751783057)) (node (lf 12249124497688531337228) (lf 882796796832153638) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13429734148748914294828) (lf 114360350015526) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 13745439023113) (lf 900827139401121836) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 7084369475098456277038) (lf 135801968320663) (lf 135801968320663)) (node (lf 712787) (lf 7231799291609604079624) (lf 712787) (lf 712787)) (node (lf 1085498367919587504) (lf 7969822192339821985828) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1006706695) (lf 3293453) (lf 972885280242204740) (lf 1006706695)) (node (lf 3825606695) (lf 6420178585559972954128) (lf 3825606695) (lf 3825606695)) (node (lf 70922862534705) (lf 117661166649416) (lf 70922862534705) (lf 70922862534705)) (node (lf 6510338079) (lf 127552744914956) (lf 6510338079) (lf 6510338079))) (node (node (lf 918828891648401546) (lf 3293509) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 91276186993368266130636814) (lf 7895990173451506008088) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259970569) (lf 891797948303196180) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 6493992585651732906004) (lf 16443613413) (lf 16443613413))) (node (node (lf 172051) (lf 734170311808974864) (lf 172051) (lf 172051)) (node (lf 12148170899) (lf 8855337962174994251806) (lf 12148170899) (lf 12148170899)) (node (lf 14966988999) (lf 882806692436803640) (lf 14966988999) (lf 14966988999)) (node (lf 8855504637150434525356) (lf 108863999754296) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119307280507029) (lf 11677491246) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639449) (lf 112161863598126) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 6125057697579801018376) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 9076770951952484466724) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 8707908156658962727000) (lf 13355835527)) (node (lf 10920940892388130586632) (lf 8264925050528321617936) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 581699) (lf 698139315229851656) (lf 581699) (lf 581699)) (node (lf 1585337444088873040) (lf 747674512547692556) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 10671497359) (lf 3424597) (lf 10671497359) (lf 10671497359)) (node (lf 131404458745999) (lf 7379562404179991855128) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912455598217) (lf 1107970730551590934) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 107762206408726) (lf 16577798375) (lf 16577798375))) (node (node (lf 17044108140563) (lf 9664225296) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973740197) (lf 7084360466799689891884) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 107762542444612) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 135253218738246) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4093812749) (lf 13087719478) (lf 4093812749) (lf 4093812749)) (node (lf 1007677) (lf 7896107282434980642868) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 6789194527430081380360) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 7969876236634862157862) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204363) (lf 16443613373) (lf 7969930285327948841008) (lf 1204363)) (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 109963377180726) (lf 4362575925) (lf 4362575925)) (node (lf 14564384969) (lf 8560181037701221892104) (lf 14564384969) (lf 14564384969))) (node (node (lf 900799099506311300) (lf 3391789) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421184014633310388236) (lf 8855337954478412857360) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027664485213765386246) (lf 738675560435449868) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 106994141370981130044981282) (lf 90169483231246) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035244958226898321416) (lf 3178857) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7583703085) (lf 7084324430306089467934) (lf 7583703085) (lf 7583703085)) (node (lf 15772246155) (lf 828752501791981604) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 108862657576996) (lf 1925227) (lf 1925227))) (node (node (lf 118208171532435) (lf 878300893987373086) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 109962706092076) (lf 65424633159703) (lf 65424633159703)) (node (lf 16175079633) (lf 7969624018563054534664) (lf 16175079633) (lf 16175079633)) (node (lf 111225898279994892218925104) (lf 16509829238) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 1098979472739041336) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 16107724912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 112163071557696) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 7969660049559096819724) (lf 1827027) (lf 1827027))) (node (node (lf 5167489029) (lf 3506491) (lf 5167489029) (lf 5167489029)) (node (lf 6936768500368374268044) (lf 6641602569237720039448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 40136939708425) (lf 792718756098211854) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 96766955749396) (lf 7315726437) (lf 7315726437))) (node (node (lf 936845489248256136) (lf 3211639) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 132504104607917) (lf 7527091324072197799966) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724033677) (lf 1044926383417786406) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 135251071254566) (lf 15906726093) (lf 15906726093))) (node (node (lf 48929945346057) (lf 1008900885470511148) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 7379562416274619760686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5570600981) (lf 90169080578056) (lf 5570600981) (lf 5570600981)) (node (lf 1085497268139327664) (lf 7305793448880598712356) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1543626759) (lf 3375377) (lf 8707800060372300988486) (lf 1543626759)) (node (lf 7046897703) (lf 8264852992934283558928) (lf 7046897703) (lf 7046897703)) (node (lf 11806492703664705568816) (lf 8855401037858544992332) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15101321375) (lf 9396289548) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603766799) (lf 3227975) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510351) (lf 7379508360984463310872) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745161) (lf 1098963531162615828) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 9002749779680795328532) (lf 16443547813) (lf 16443547813))) (node (node (lf 3556941829) (lf 810737552788455440) (lf 3556941829) (lf 3556941829)) (node (lf 8929043885775664726162) (lf 112160789856286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730767) (lf 972878682836893752) (lf 16040730767) (lf 16040730767)) (node (lf 1648379043718709294) (lf 135252279214136) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 101715094446217) (lf 864790095440904244) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 123156980039726) (lf 12416639157) (lf 12416639157)) (node (lf 103366625961301253300994070) (lf 7305649318299359805448) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547829) (lf 1044925282094219300) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7305658333200028598407) (lf 3522845) (lf 1098997064925085784) (lf 7305658333200028598407)) (node (lf 3154468875) (lf 7379508356586416799760) (lf 3154468875) (lf 3154468875)) (node (lf 1630403) (lf 747682759421771784) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 8560081960708442816524) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11745222795) (lf 3424599) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 8855301930079440338968) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668971721) (lf 11812167728) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 7231862349700968775702) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836387863) (lf 878300893584719896) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 8264952087519248678956) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418129) (lf 1071965573368102982) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926084202601) (lf 129756331606096) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 19059408908) (lf 1008913531800387648) (lf 19059408908) (lf 19059408908)) (node (lf 417835) (lf 7896125296833490157620) (lf 417835) (lf 417835)) (node (lf 9076770979996205891734) (lf 7969786148149640167432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896681) (lf 7969930279830390702118) (lf 16577896681) (lf 16577896681)))))))
set_option maxRecDepth 524288 in
private def p36578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243c47ac94f11e9470643b8458a36b11dc8da51bfa202192c0a685bc85bf1c9416f424d80f2087c1db824ca37b1ba425050bb843e42ea8dac5d7094542ee1d690baa3071c148c1515f828a06ec0c4494783be46d248dc07b22bd158e2b1864a8bef11fc03d85f7096921be00380e48fd70d743e640098dda1c843f5893f128e2534460891b10de1a7c0048188a3771ea438e4927929a249a2b7d1770ad715ac320856e90b3252c42c4931928224c28dcc2970d8e14b48cb45ed83ba17b28dbc1e1236b010c050517d8da645f28d9c0f9014522e64a888b9080946c68cd9190a35746ac04551af8d9e1c8c3d08756a35b1a2425051ab909e2304472849f88ee127a8d4c1e1008602728d3c21f217546963fc83bea347074c05051a18fe61aea8cfc7f90bfd125e23e8496a33b12848cdc0e510ba237a8c4c6450c8217e2469c8d3129a01a48c4486b929621aa2f6c5ed076206b28ccc5150ad9465e3908732a2bf1be423f84ed22bd465617190dea3271abc3588028a1c311fc37b84ed21c1464637784a085bf0b7c15480b1051d463e3278392a20b01748bc494589ca1c7240fc757103e44123f7c6f108ee459c2ed88e30fde242c4a2518d843e092a8c5c7e90d75462646e912aa2f745ec0455187803e03628c2c7230ead460e1d7824aa2fb11f48be518190ce220a3f6c28b08351fa628d872a8d2b1fb434a87e8a2fb01448be517f8df6438a8bec4f9092d45ee42788c111ca44aa8bcc4770de21754251517785ca437a8bac1e30145426e006801d213545ce85e88dca233238c88c870ea2e31acc3b9516f856e151406a511992162492300c47f09ce44622ffc5ff0c7e18028b4c47500ce12f42ed916722d206228b6c6dd223545ae23e909aa2d321b447051678de2176c251516583b6458e03680a087831c0c03884b4877f0efc20783c090bb250442e51618d721ab48afc5eb09694576008800d0351456e00681aa90db24cc43651598a0a028a1c9c5a122050e3e1c98409071d455e33084a70bf142ee03e90baa2ab167c8a9c65d0d051f9634f87e51236253449f41b18082026c00b80d4835b06c400c81aca2a345448a98f2504d23d6a8a9c26d04ea3c6a8a8cdcf1b8a09ac6df514f843a012c119514d887a195c8784aeb87ae0f241e98aeaa29714542b45149828e05a22d6c5ad0c4a1a12451c9371145451e3918772a28b02bc068514381fa00a28a0c0bd1d2144fe22583b8a27b051c0d5513b8d421a8c3b95139815e041a126c70504991a1e31b863b0acd1a1634386370d0922de4a488b6a26f11f436e8498842b113c10a5135815e034a899c1f501a524ee4a6893aa26308841428028a25f111c233512d80361aea895c6f3094311dc250512988ee01a4251493d926624f2893c355083543a60ed90e8a24b01440b55123843e1c0435d45e5829a17942de5121881a192a88fc70100de0922456c9411159236e46d894b1091447614182f891ef252447b511b88fa13ec88cc047092d42e610c90b90455445e211845a891311d4244449d88ee127288ac94b11b5444e88991151e76093c792511584ce096c78b51139e323d2c12a8f30a22318f43248548a21f01b404e510d80d6292603885689483294452481851481442e03e8568a21311d436184cf0911441e28a8548a20b0aa420d51038cba19fa880c7c50c9543fe14180b1020d43f687e811b021a3a9287ece35022a394a87dc14702d5036e0ca8663042d035e06b800f01b543e62be8120a1e343c433950f7888205f410450f58e3616943df50f38cea43c622e90ef922a245c465421383e2084a876c6110cdd17862f090eb90822212238c651105105ce41388290f861b5c35d416d82da00440b9446f843a011436f838104710296238840708dd028e052800d014543a603680a2906f01442494835801620dc41a50b1866242c2439c94910e5439e3698490a1cb1b5438e50e3843e0eb412550e18bd212d286fc21f0df60922175c0b105d6041a86ec35d0835436e23f84e90df212d286cc47d043a014c01445438db2150c24850d78db2150c24c492d929624b2663ccc70c95435637080530929235e48588d691231ecc1a6488b929a222a41fc83f112102ce0fa80b285bb0b8416e841a920324cc48050c98c9a14542c985489113156c2ac82fe908f222433a8847123122068648880a1a71c1412550d1843e0932867c14b035143360a381a8a18f145486350cb820a0bfa864c9511219431e2c8856c842b19940f881050429431610f87070499430e396829ca183235442ac94110a942fe217846ca17b253446950bb8e0e092a47dc95111f523fe433890e913f253c44f4841908223fa85cc8d71216223a85bc6510a9d42d6459894910f142ce469894d124124d614182fa9087210c49a50b1885a119a857c3e7212542b620a8302a1570884111841aa1530a0c16250a7886a1d5441550a584aa3cb2851c84310ca048243bc8c510cf253c43b4845908a219a458c94f1161428624084830c95427e1aa909d850610c420d509b8dba125a466c8471199229e4a888a6a13307c410a5097918642564a88880a12710ac23350918876108c184845d0172232c0ff908f908a21f2846c0b903fe422e090846190ee253c430445f88c20fc422f5089884607f2843c657087a0822842c3cf0872117a841c51b0acd) (ReplayFast.packedGroup 6 0x3bc40a8805f23723c7c76b8edb1fa63f5c8698fc0a3f33c6c8fc8f24979b2f3474f521f91c2240430c4bcda2da457c53f894d153604bc8894a9b9e4215ac4a091f51536487c06f921d179a314c3b6858718a9489e226820ea43f48745aa520583c6486a8b6c0711292250c53f916d025e3c9478b825b1e3145b603891678082027a8afcf21240a45b48fb8f209f8701bc04f4fb9a2ce3ee47d1825b1f5929fe53f8fc322be078478e880b1d7a171c795515f9c8e3c8453f8fc303c6487c9138f1d0a52457a419c83323fd457e790920b0ad6476c883915f153148a63448488a44f01c44a189492435268e07189a30015487e8b691f79e3e12e478e516d80e2250c78e84cf1e49002e42e800a9e033c042678efe9f873c848b68a7f1f86487c3688f231e3a1704795516da2da077c790920b23ee29fc7e1894d0ad6457c54d516d94fe45b2912c2e5223d47ee45f88d4a3ef29fc038894922da077c90d516d9e4647dc75e4fc392a201c44a18fc31f82133c7e94a7f9d3e48148fd86d3242e48940f081e322da3c84905856b120a04f453f5225a3f61b4c902921f9e42482c90b894d0ad6241409e8a9aa3f748148fd921f03c2078c8b6856b1e42482c53f915f811a04f47e6921a94ff0e3c53f8f1b1d7a0da47954e679c8a175c7334ed78bae127c6188c5511c20ca4436915f1dad487e8fd921f03be3c849059205129a2a6c046813d0ad648947e68f16a44b3c7c23b912b11ba488e030821b1d7a391c7788145006a02a441a521f9e42482c8fd9205243601bc90f9221a11a04f290fc94d15372a6c90ecf1f1e46175c778521b9e2e486678d825f1e4947ee023807123f5485e0388942a40b011c90292158da6125a909c6f50ad54846369920f920a15aa902cf21240a01c48ec52059e4248148ec520d9a4a192a902c04723f712d43508496a3eb199410851ad8a52122275ad1ad091125364a68eb500da47d44a191fb008248147904eb580da47d44a191fb008e0044790895103b606ac0d7844d2132197c3154eb39d6a12e47594833906623424a6c06d23f600444a6520583b6024c902920b9d3e043c72352059536250454e86071e4547d68fd801100da253403681d923ea3c6a44ac895047d39a673484cf1cc93f0e26c84cd1f8547ee8fd806d2409482637f84b49d6f3adc2618eb4a40f3adc2678eb29f4b3ea42678fa4a40b02840ec8f1aa4073c9426c8f22a4031e643c48fdaa3ff14a488451fd903a1f0c40d51fb878a01b479080a122ca074c79191f5128615ac8df894123f6241478c8f2f014a19b422b8c32a3f73af479186d323ef170c78e51f59e4a47dc2b591f51f9a47e61388f18a3ef252479291f584be3c5a8f8c147129947b631f86450ad147ae4a491d8a3cb147401451d99e4a130c78f51bf9e46130478f51bb8cbe42628dcc47d0052031c2495167a2ce3ec412b8fa8a2cf097c1388fa0a11b15ac7e6c2e51f7f1c04124495192a23f3425c8fc092a313342608fbe929f19748a5494d835606bc226894b8cca42624a4c7070969250e37c84b49283440c32e91d8903f1b5c40f4937a14246fa499c07923e12476214908c8fdf019c3f7491788fa47d248ac07523d9242e02091ea921301ac8f249058dea46ea481c77d2371233e23b916684570864115423f843608fa251c4770945129623b84a490ff233c43f4869919e21a2460c917122920f6460883c909f2304427483b921620ea471c90b11c5215e485885691db24dc47648e7926e239a44dc9371135219649b88649167252445948999292226245dc94f117520e64a7883891d3253c47448bd92a222f245ac951116923ce4998942917f25044794853929a214a1a9c94b06a520ce4a588328d3f247434f4635921218d245ec9030c6922ee4828634880b22fc20248af917a101241cc8bb08090d4e4578352801720e400548339066002a41dc83b001520f641e800aa323018c8c8516180f645828acc1e322b10f0623f83c0a20b1324882511f843e447a2f2c4830bc944ae034912a81b707c406d483788fa20da858c4472161150e23e8542a1af11f486b50e788fa439a872c6fb21c90bae03a82ea82a307cc0a8428f84420a3a124c21f0491091e10f82468473087411c4235843a08d211bc21d046d091610f8244892711f4249449988fa126225ac47f09690d7e111835e8b7b120c2de4233843a08ca108c1f10421085e0f88216841f07c4107449588fa1252248c47d09210ede03c83b68bef1c0c2fb517f80f245fa16fc22105bd465603a9194a18b01f486250d588fa4352853c651214d47d629f8494a3e700a43578248a3e3087c0d680f5048947be0c68028a3db04a404f51eb825e026a164c06f043e0b8c12442c38586102c16451e98c7615b28f3c15303d14796094809a920f1ddc38742ed8c6a10141768906a3c704a48ba51e1803e03428efc0f902794776277847f0bd20f028edc63723b318ec2b4509f8896427a43ec14b035d0bce43e840505db245c45f424b80de087c88f870105da0bcc12551d780de460a44bc8c1112d092e12591d5874e106a8e9c5150a99474602384fb22c945a63919082a1a705148b443b7843e0edc86951cf906a23728e6c6450c05472e16580e4875f087c1d78705048d472633285150acd471e10f824b04920e9c16e5183843e460a8e2c5c92387)) (q (ReplayFast.packedGroup 6 0xf041388f1a87831ba403184a111be22fc1e087810b1320cc2c743c180de3ca40a1cfcd1e31000e00185891e3d000e0018b3d1e3d000e78f8f2100061e6408a8061000e12dc27383c10286163c45f892304e23c74361870f0dce3c6c8eb8f2c8287139c383806f234e0924225839508fe1e6408a8305043e33e478e81430eda09c478d90bb23ae092c1f18ef11e5a176421a8ba90636310a0a1c6c3096e315479482ff00821b94144870f0052247c0a1886b0b863af48f88ef100be184c60e43c180c2000c8d3827107ca3c6a001c00700060f0478f4589800e0f062778f22800701840378007096e3c841e081091dae482c78f8fcd121613c42738707234e3ca40da8f251e3a09241ca86e50f021b0c165870f123e248c49688bf0b861d7475e872103a63c9c77882b700be000c2c4852101ad000e2be8921123e42f4435910900063076303818887833c6400383c1183a0184037890b1e42001c030806f1f9a315625b8f1f09ce3ca478e8e470f020e0e071852907050f06030806f1f9a0f042b58b3d967a001a60ecf1f167b13c479243c1800e2cf402f8f1f09ce3c7477881d307812d56859870e967b3c84003806100de3f3459e8097013201bc25b8f1f09ce1c1c7948f1d04921b9436182cb0e1e248448f8923217a216445f80e301ca163472380a70a42034a59ecf2114ff1e04794494d889211b2030cf1700c2001c4a6850509fa3c6478e8f230b82095c78d880d1e5525364a6825b1e4925360308f18912b1b1c0548039052e030c860848890db096c7e9458b8a4e44221d3d109070747ec2c640619d3e3c5c1d38895000e14147918f21000e086c03084b722562384480894d10da237423b84f10a0a0e0c2c58095025e391c1e080a9007220d40a1816a8707482c020890b003201b4778921d106618640e081bb0b823c6c75e816f07063caa2c5cf21000e12dc89588df117e25344368a7f0b16148429485271c8e3c9c54dc2b7036121b625b85051e4644ac4708901036a2a6c0e98ef10bae21b254dc8330c3217042e185d51dbe1ffc770494d89fa3c7244ac007074e13c478f43a7929a0e9c0038f21167a3c5c25b8a9b1e3e44ac88a891f1e4a3c7436188950e1d2cf627d8f22960b45e42ea921e929b3c5c00383a70c0a141c54d9219129a3c9255bc64f104525364a68007096e3c8455b80470212482c04d8f1f002e44ac8b791151e4e247c2b74ab79e42001c25b804714fe3c7c89588df117e163c2c5878d0a42268c7934a7f90663c82506c8672111269624c86d90dba3b742e28fe093471b6424c494d800e07644a649858d821c3a4a6c1b50c0a12dc7908f1f243a44ac470890110db20cc30c456f8d7e1e3438743a7874e3c5a1d4c3a9035d0e9e00384ef24323c8c0038071096e3c841d3856f1216482c7928e4701c614a446a88bf0b1620ce3368f2e8adf077c1e0c5c31d790e9e00384e71e390da6223846a8317445489540e79d7a3c6c0e38f22800f001c03783690146028402089492441038e01c91fe800f3a7c78b800706d225341d380e31de244ac47288970de6018c0c591f502f60e54073418b960a0f040c280e7847e0b3c78c4007800e485c78f40e39e2e25341b483a7000e485c78f80631e42028c09781090de644ac46e88df11ca42f442e889701c6039c2b591f50dea24143d486a302f60e5411f82cb0ee505ee0bd8b5502fa30720bdc18302fe2cf2073cb050bb6175c79688051e45038e72280a901ca0b5478189050d7a1b4c77f80392359001e74f91131e2e25341b483a702f6028c084856f025e3c7c419805f2256237c470885d10da486c4c280e301ce001c054823d0316399c2ed88091cdd26161d38f212256237c45f8f2502fe391c2b588950b1a315429587a51e4d22563ca8f2e90672c142ed85d724363cb44048f228adf253477843c1a3ea2ada0bdc3a706d2253479080712412028c05081090056011c020804323ea3bc402f83c10ade2d544d2817b134602a4723456f80be3c9478b817702fe391c78e821b141a02a441943c180be261478b8e471e52488c05482d510b603921d3c3691e420f041d38ead00de252453f8eb2874f0f041d383691e4215bc40883c11e420da42b792171d661b4c7588257241e3aba2b7ceb7240e01c453f43c186d20f040378949112a01bc0508041014615bc09e4895878201bc8f58f208017002c07243c1912a0e9c40883c0979b011c369849487833c6c44a83c11e2e2f34790921123ed3b5e08a8f189cd319043414a9b8dd61bcc7e748959e4247641e0c369129a3c8403883c11286482425a86e31536017c05080a3008e01040848fa51cd202a476b82d51db603941cf885d11293b6e7ee84cf1f913b5e7ed84cf1f8d2a6e7808a7f808e02821d3cf21237e01c44a1920286d30e9c0f181e122da457c53f894d15363c7c405838f1de23af47958ed706d23c6a76bcbf70bb620147964a9b83c601049028fc3025e47e23c9c449041d0e9e74f83a722da457c53f894d153602340978ed70df6092478f8ef11e463c842eb856b0eda315438e8f190f261b3c7934ed794fe25348af916d153604bc1d38ed703be3c8c4068ebd0b8a3caa76bcf171e362f3612b8f18874f3a7c5e6894d22be45b40378a9b14fe04bc8fc91d703be087c02081b50ad647b4380911f231a1db41ca83a707c2) (q (ReplayFast.packedGroup 6 0xc7496dc08302454b662268663034a084a96bc65518894b562268193041d4b4e331819504214b46331819504254b3e22681a1041d153e3a5854ea59b4b0c47f8672a5974b0c47f867490d321a448c52c98c8a19042fe43f584160a964408672853f0a941fa829ea58f03742b851cd8cc247342b852c58b2a4662961c429017207fa960c65716a1412e8258e25097e41728c2c7a323094afe07984b10ad519fe05a80dd0279196e32d861b0cfd4af62db860b0b994aee31b863b24e94ac6210830925614ae62cb9106a56f18cc29185ca86031f3c2e642fd8602104417e52b58cc2063c31185fca56703e43b6833b05fd4ac613e82a0a55f1d2c2a352ad8c9e4552929c62724a54aae3828246a5531cb494b52a7814a4a962238348a5470fb423552a18962452a94fc043013d4a763138680a53710bc1f052998c9e4a5e2178828a52b193c34052938c7217f2948c42b07ce11aa947c07504894a36186827d0e5e0304150528ba34e15aa944c51d0165119e223833708cd4a1e36d8236a15f111c85751718d5a45c2942c7c70b794a0e3ee838aa5030fa4235527f8db608d21b7c3ff06dd49f62cb813ca15f0cdc857527b84fa0c3415052798a2a151a93bc8b3114149d62d1876d01f215b2939c7dd104d499e28e92669077090489f469f90761a7a938c7490e7a1aea937c59f0d0949b619e924ca4d70a0c07c82f8a4bb10d492e5269819249a28c7c627231d49a60628028a4cf03b405952658db2125a931c43524c3193c413525f916e221292ec64f2471496e3808246a4b301d417f525784a63faa92ac87f11f1494e2d88684a43f10b4198921ea4a312bc35d43a3847a0e8a927c33f249b0fb4052524b8b42454a924c64f247d491e3279222a48b196c30e8680a4871874881524180ea00a291fc65d0d0148f632e85a12477193c34152398e9a20a291bc0cd058948d61f480a4a46311149185233888a10bc918c3e308d548862179220a417113c905522f82b207f2916c411058148ae3178532a437030490d52238cb6186c3405221866e487e223846ca43b0d4445c521b890e485c9018536a433480c2985217884a0304908c1630401482e07a91baa40f03d417f52058a66480e476887aa3ff1b7c11a51fb90ce21c2849c44507b6424a8fcd0b506e947de0278232a3e31b5411a43e1888a0f8423550f9817a037c185820b21f247ae4328886a27b074c89e51d98daa475e0228236928b13c490b48a98da6251216dc8a905b5473e3d3871c85eb01d417a51bf809608da2f3c6e10bcd1d860278760a373198c84c51b5809205c28a4c6e100a63aba871c07921c50e16027838522910e1e02786df070e08e28d6c04d09254686370805309311ca6394828ea323192c0a485bc9fc30b8c7f044e38bd6138c4a4516f870208e22f3c053092d178e2f385e30c95245e36984f5122d45b60298eb0a2bf01448b54917809a245a2b1c5610ac5447e45f884c8ec31b543afc37f04711a4e3af86930ec1443e3668488a2131b348d650d38f6613d438e50c18a2e1caa859c6f90e3942361aa83bc9fc304b41a4418b831621227eec07d238d3f6e09987b3069d3f5e03c8eb09f9f0ab48e386a1047208dc1bb82a705ba106c1d58244855b0ab41be82329f931c1c1244891854e106a173c2e708c622427e3c02d02163e927dfc6ef00ba00b408c8f2b09413e9602b91911e57236c04542b986fa0ae278fc06f01413c0e0ed910e9e03141402291649dff1b7c11c41438286027a778c35508960ef2770c6370bf93b7e21890a882a3063c0a84edb80da07640504ed7808a01bc7584eb78daa08da15cc2b904653ace2eb84c109453ac637d86d51d5f46341248239213e08da756c7b30e3939be37082369ccf48942b54e45855e08da60ec145015200d460e4c5580da076404d4c1d88ee473c4914b3d808a08ca41ec83d11ca1292582c06f013529fe33085f8934b01c4278809e8aa3011c27e809e8a97152c31d855093471c1c07c82489323441c28a89418c6e159a17ac2f51f7d248e03391b491e71f5435d400380063a7a45dc0390a520f02419c6731176243a1e0c58d11e223bc85e91151d69039e031919105a6466a030c3550711001e31f86450ad9000e00180631e420184037800701ce0f048eb84b71e463cb428284fb03c61bc47928f1d09421b0c46e9115217a247c071870f1c8e1e644858f188dcf190c32485688b1345cc8c843c181ce000c0318f2100c2001c03784b71e363c8c28284fb1e4a3c7437486c3094209c488a8f19123e3f3453f870e828718a404d40e78006126c030806f000e12dc3028143090a141c37d918d072a0f0407391d70dce3cb21e0c00309360184790806f211a3b5a073c00700c2000c24d8f2100de18140a184850a0e1bec8c6824900c6087c25b8f1b1066039c79683b70b123bc404c81c10781039e78d8605160a06d40e080e723e23bc2373c06322f2175434ac8e111e61a521e0c56b12821dbc4c883c08b1315ac4a0876f12de0f0638c91a08287050c0038f1d09fa3c920a1c6050006018c790849b00c201bc00384b70e161ba428384a1008e237c88a88bf123e15bc1e081430212482c04d8f270a8a077c4d241439e42001c25b858900c201bc79087990286126c2b543c18dd2018c2509115123e15bc02383c124163c9c2a289a28783) (ReplayFast.packedGroup 6 0x7d40f9847f26a6087c014802b09361e1c67e86490832190c209863d0c8e4d742a48cb521763f248d3881123060bfc2fe89431346222499e8aa31b0233bc6c285d9037e0f945284aa38c86191c2fe8aa31ada35d46b58cea9547190c32385fd154632b46c585291acd2a8e25b8aa31966365467b85290f1201640df858d223e022a551caa30a5232646b5c5d915552a8e55185d919ea359e3c4871b154d222632186470bfa192431e854918e632246428c791112322c64985290bb22a8a65ad35326ba32d43c386430c9215b46b3863d0a9233f4206841308d235ac6448c85190632542948457187d35ae32186490ada1c1c99e8d6b21c2434407c8d7709a2356c9828d869aef355c6bb930588ae2a5a6b5cd6b1ada13446c04d6b89aa136c6b54d67a60a31ca65ad3630e3633f43c3936526c613b4324863d26ba15242068643082611a433e8cb504de356c6b18d571ace357429487890cda318a65ac63d0c8619f46558cb1194a32b465a878908ae19b46235365a6c619243c3863d26ba15249a98cfd18e632246478c8502361e24294871b154e268c09d53638c921e1c31e935d0a9233f4206841326c631cc6448c85190614a464a846908ae30ba9b1ccfd04de34029b0c7f907794d760fa81f326a61e1c67e86490832103432190d909ca0afc4a4856d26ba4cf49b0936326b6190c32390bb100e17f29b1c4e510221c1c87090d101f22a829b0ccfd0f0e4d4c206841903ea07cc86c82bf26ba07d40f990d926c20994790536189b64d82870c413082e438448d83bca6c307d40f990d904ca4d6c4088d26a6bb190c324856d03ea07cc23f821f005212146398c892612046c1498fc901f229c29a9d35d18fe4c6c67e81f303ea095c9788c8321b21d844089352a69f4d3c63b535f8d9e105c32387230d76203440387cca6bb4c6c67e81f303ea096413792f11a6a43643b08811267734dc66785c31a794c6e99f8cfd191a096469f530784de358265ed30719e51e1e99f8d0b263633f497e8419081a1b3c3d68cbd057e4cec3c381f503e64364642871d09fe322c2e08c91070e170c63b4787991e07d40f990d90832104c37d919318fe0bec02782d126a620443c3535398ee32149a7c5c319154d260168033194d4cee0fa81f3081a106465e82bf21b233f4681826f1a022034408876119b2344265ed2fd19fa4d4c9a4933b26364bf49a785910f5a1b3c20c8413197a0bec9acc6fb0e394bee68184bf1a0932f698d92fd269e1eb467e935925f632f4531831f14f14d669a792fb026d4d569aa935714ce0c3454a535786120c5c537535594c64d5453c4cbda1be32f29a7c40d0c7a4d3c4135355864629ca66cc5c70b8233629a7d2fd26a64d2498d8cfd0832104c9aa935726b20bec9a7880d26b709941378d1ea6b307d40f8859d020d4d5e9aa84e90c864c6c3248570a6ab4bf43d686cf0eae1aac38e53538d9e14f427a8490a6934c6c97e8cfd190a323c367841908264d249a782fb26a6231c3b08c910b8e31da9a9c7ad269e31fc1688787990610342098c9508d21e1c22b8bc6a6a3103420b91f125ee013c1c6534f881a105c37d91f125ee46343ee804f07be0e329a4cc7d081a18f41318c83268f2034413531ba5fa1e8c9a393490d9e4c6c8c2534da69a132425f8d6ca69b35a426a8d7aa69700c40168c9ea6371bd498d5349a67e342a9a3d33f268e342a8cec0a923394d1e37a92fd0e46103420c82bf0db6087431e88270faa1f7435d8015047125ae303896aa68b1ffc4135343896e4d1425f93431af94d1625b8d6f26871bd438e53418182298a99fccfd04e631ea99ec11d022e32aa99dc11719354ce632486430acd039e054810d01cd4cde031919c89470174251533583e6013c0b553338e46448a998c2551a354cbe23e847f0a194cb66a4932b0b863342995c1f302d54ca60f981f10bd606aa993c22d057d4c9602e805b00b2352c69990bb19cd4c8e13a826d1a8e1d7c68d53218db213cc98fc53d09294c766a6847d1a9220342e08d52a32707cc0fa9192a637164438e53198dea159a98bc6490c861bd437c8566a62b103431e880b104d4c4e0f98413082e07c40d581b303ba0eea85cc4b702c642e42445311823614a4534530f87be4632986c0a9021a030a87ed30d008a4bbc17a90fd02b62b1287ec09321fa29a2986c0450086202c20684170722058c5bd530b84ca34a26bcd30b1af2136c6bd530b898a13246c048958a5a225246bc92911ae1222444c419082631cc643811b11123222984d30900a6011c63e5309990a01146915307875a4572982cca7097e329c65484d10ab632aa981c1f303e206d40e181b71a3e338c1d681a8a603195c1fa52ff80a23332976c1f503e24bb22f4c5e907794bf6206863d105147ce10f91f29a8311fc2b84cbd997a0b4c1678d40997b1924321863d0c8e32f41688cc6a5f707d40f88597020d4be61298c80a5ef07cc0fa8237043a1a9c01452f5887a116a979d2ef09fa4bc6978824f04ca31fa978cd1904b231f2977d2ef04ce096c68c52ef9a52093c69f52ed8256041a975c267195d4ba60bf8206a5cf1c1c8a4c07d2291231e1c082348e8f03040ff473b8e761d1c35d48b788720e8422d88b7118d1c9e393864aa5cb088410f82f8a5c7067c0d18028a5c31d1439c86baa5bf1f643f086baa5bb)))) (q (q (ReplayFast.packedGroup 6 0x1e1e97e81870c9218f4055821f0bda1524056868905ea33f464d841903e610340fa8d6f0a5200e4373847f0052011402182bf1a52336c14986cd217243f45cc84cd1b111a2617a86490c8632b42b443c1805211fc2b440ad878202ac0c3821f19fa07cc0fa80ad1b064ce423f8029008a196e1338f20815b02ac0c3821f0c9207cc32181f5015a011432d40ad99fa02ac0c383c1015a192431e821f0bda152420c840d08260afc99c8fc905fe1a2434680f926211a366b782671a45196e01483a788fe159a056c291065e02b432d432f808a4bda056c21f0bda0cbc05684cf195e0a4c69440ad843e17b419781f303ea02b43c3847f005200ac344811b052614a46949201074d1a269758c9e8783192405581870832190c20986fb0492463417f83c10acd196e65582931e410cbe1978ca68783104c20b894509e246cc1f2819b26c10016294800486a733e41318d00830f02ac67e8419081a104c31e8d07030e0afc346835305f64ce4977894509e2196c23683c106362dd21e0c6490c7a272c5df8bc50bda15d42a48bc086a70f041a986888f0f1924321863d0c8e32a4149920c8d1b0f0467e83530d1233ec1688d0e8d13159468245bf8e461e8437a8772878333f4209841905f2061c97e86490c8616fc35886b70ada0f0497745bf815616fc2f6c1f303ea11f402380288b7f33f420c840d030e0afc97e86490c8618f42a492ef235e15b21e0c7a10ee50d4e24d818719fa4ce497792fd081a10640c382bf01561b3c98b91af0f42444427e871c865f0a4c69141879a0e07d40f990d90c9218f42a4821d01560114014818719fa326c0fa81f3043a011401490d91a0614a425c8a0b19f6096c12b8d0b1a0214143b08d0905db170c664418788fe3412056c49b267102ae3c380ab1912222467e86490c86159c2b4825905ea34ea055d2fd19fa4cfc3c38889015a1b3c324841903e6103432181f5015614840c3933d065e159c2b487a1235e0afc86c934305ea0bb429482591a6d0bb66548ca10de60bb2197c1f303ea4d2c86c934885db0174250825904ca09bc4728ca1193e3294427876122fe022c64b81b71931061e055852119fa4cfc3c38889015a4bf4324841903e6103432181f518e614a464290d9057e0bb2055d2fd19fa4cfc3c38889015a19240f9863d03ea02ac6398c870236061c63e90d90a92321499c91af052200143cd8c94800b12e401c858d117623c400288530185061e67e80ab18e6046c4448c87267e1e1c0568419081a190c323822505260afc13192f119061bec124917f230631e43018c930bb629ac07c813a815733f499f8787111202b405593151af102ae67e8787267a4cfc44480ad03e607d40558ca900ba0964132826f1942327c65290d90d124d246538775078102ae67e8265030e00b467e8787267a4cfc44480ad0c9210640f9840d0c8618f432381f501560afc906805d04de4bc49ad8353043e45fc8c188e519c6180c697884f0bb6022c4de8ba1260600a497f91108157061c67e8787267a4cfc44480ad065e07d40f990d91ad231c4016825904de34e46ac86fb049246348bf87610d120b2c1ca8ced19ae1dd4055432f8f0e33f499e8889065e237c45f82590b7d128e6b884a3198516fe2c6879b0c92190c2b3856905ea3512197c787030e33f499e933f111202b497e826f065d128e17a8d36865f01740fa81f321b200b419784a30b7e44ac25092291a6d16fe3b0805d03ea07cc86c917f0d121dd43d088bb1ae2335467581b71f7d128e3b0805d03ea07cc86c88d9109e022c12c84a322fe460c2df8ceb119e35d2251c1b503e607c466781b7038a339469e85ed0356350c2e986f1094516fe02e91830b7d1a2687288110a1116fe1e084a10f361bc46cb432f80ba07d40f990d9005a355c12c8d35065e212c478808b0b7e235442a930d19820bd43468d628b7f06d40fa81f321b2355c0f884890d12128c99a85d319a606ac0db8ce8865f42f475a418799fa1e1c97e933f111202b41498187109244542df832f06a51a363c4858c86a71924321863d0c8e483468f805d06a645fc8c18ce3119e34ba2dfc26f19f90d4e8958d18865f0a4432481f30c8618f40fa90d90a920bb68d78566830f33f43c3933f111202b40c3805d00b6016469c8ced22fe09bc6ac418799fa0a4c0168787267a4cfc44480ad0116096413781871a7234946ac917f0ec233b40db8cd6830f33f418f826f04b20a4c3c3933d267e222405692fd03e607d42c688ef222a128437186ef030e11f486c8d191a56268c68f418799fa0a4c148933f0f0e222405692fd0c9218f42a491af02b634ac6b1876119b902de8bf8cf4815b19240f9863d03ea07c46578c8d1b0635f4016933d098a11dc02e80ad030e0a4c694821d21b215242858a09141602dc014804f19b607dc425808b04b209bc0da81b71a7e32f46b041f782ae20d20c3ccaf191a360c6be80ad098a19240f9863d03ea0994694821d21b215242858b99141600a4027822d19b6058c5fa40ad83e607d42948d6f21b24c2a055c059028a06dc045884b1092213485e885310d622b424480c30312061c197868d0d2216fc0b180ad015607dc32c843d06a60bb2444d33f1112342a659c7d5104d22269a992fd111232b6367847f0e46448c20b8647234e1fcc551c7d50f99268e10f935e9113) (ReplayFast.packedGroup 6 0x78c25183c1043e17b465f4c7187ca46321e0ccb90781128e035806f00e2128c1e0cc710782318c67c44a38c86192466b40038c92190c00184a3199e01ac037807100da3394673825b19d5333e251800303e607c405580410142464c1978ccf19c206ac0d483b100a9333e66790e319c6339c1338cf2865f0af41974ceb99e6335e4448570999b041c2b84cb9881a18f49a344a398c6000c0f981f119c201b40d581a907620eb467c84a30781318e0228cc28947190c3238055015a20442fc40558c86191c27885050bf1000e02a800d008202ac00187230086011c66684a30c9218f42a48c9b1a06341c65c85291a1e103431e88271a2a1e14631866d101e3422001c0550082000c2518649008e18f40208043001a02ac666854919dd333609a80a30a0232fa65cc6430c7a1a0a524c7af0d9e1d5a056c7af0d9e42ca001c055001a010c0228047015a000c524921f0492028c67c8cbf0a0a0f02524c0a3096e003402080ab0086011c251834d0596326c65f84ef0a0a14046828d0b1492341c03386e91972043c8ce41318b8e3442001c0ad00aa010c0208045008e003400184a30261000e05181f503e2487c0838ccd09d613c47e484ad000533360f881f5020e02ac0518ccd0a021b9a666c0a30c86192466b933b199a140c98c4cd783e2190c0fa81070c9248942b84131814601540068041015604c41a64cbf997e3422098c05500860114023800d02ea104c20b87150262335c1f782430785335e206841714d71f741c84131a306202409840ad80aa003402080ab026a0254094833d06660d040568cd702ea104c20b88030fba29ac1f74cd7881a18f44134a6b87861c1c37340ad80aa010c0228047001a05d4206841704921a3405686d7072229ac098cccd267502b60098015081a18f465986ba80ab05d4324840d0c7a015409880ad1212335c050890b013633ac2518cf70a920e0c3ab8333268e464c12483c119f10e0e0f981f5070533de321864709fa13ec2f684e70bf6087c001c3c1000533be206863d0eae1b5c4134ceb83e607d435a86b70051335e03880ad1212015437343c199f6095468540ad80aa33ac66b813100aa05d432186470142026c05681250782333c27885050bf64cac99d8003049e4cb46a643c18c9207cc32181f5043e0f0266bc13100aa33ac05085ed043e335a675c6490c864432667d2ef199d335e27e92f3199f353c9988d328263015432486430db6330c11b82bd221a02aa02ac055026204d4055806f081a18f49a38c70997f33242e18d0280ab061c051809b096e140428184eb00aa01ac037932b2676333436d8cc3046e0af465f8d6f19b6170c6c44cbf84361bac12d8cbf194635346a58c1d19a133366668ccf0b86349c12a8d88999f348c12a8d6e999b336c12a8ccc99870ac49434cbd8dbe45ba65ac6d51d5932b620c840d03ea034c06b804b058132ae25f84a0995301240684ca78c92190c8ca91770ae132960989166994307cc0fa821f00fa00a264bcfcd0ad92926324864303ea07c408382e90acd236617180751f9a19243218ca0894719243218a49094623643d88c9705c632865cc8566992f236425187af194204a464b8c7a9943128c46c87af03ea07c464b8d0b19f631ec0358107066a0cbc12a8cf8993f09547904c979a16098467d48d98946292446c4c73a12e116a46cc0ab00ee19243218567015601d40358c7b0f5a282226fcd4f0996352a251ca4911b21ec43d6859b18e6168c055800d094631ec26f8d0a8947061c03880a303c6128a26fc4d709be09cc6a493211a9931ce20c841305fe33f465c8c9b1a1e342c12d80e719f634145ccc07d1f91236646c8a4997321e843d187a5015619243218a4918f6442c5044a498c92190c5244c7199fa342c12d8cfa97331e943d080ab00ea01ac98d4a6b8826105c1f78809078528265048d3304e634fa504c25904c2353a4d1cbd1186e0c3c699823d183d236632486430ad922b61378d349113006c00e86f526bd149629288bc8f0f1c8c3808413082e1b3c4d191230fe60ef2346c6cf0e391a260558cfd1936043408b8cb900d631ea32dc783142d128e32d84a3097a134c6bd465b9ad235bc2638d6c8947128c6be43838d4e1aa401441878db2011c27b931e8157061c67e80ab043a087c97740ab8156196c0228383111233f232dc383015633f40f981f5005209c4133825b0cb6026c35386888cb70e0c67e81f503e600a412d82710d4e464c05680ab25fa1064206868d0cb60afc11c8d01261e33ea346c25b04ce09c40508689a32633e467d8d0104720f748c6465b8d6a1a9c2d785a70ead128e25d8d888707342c0c3c0ad01564bf432484190c86104c36787ad0a061c7437a86fb0df20bec9768570815b4bf40c380ad0706128c3448d82894702ac0c38383015a1c0467e92fd231a128c36d8045047209c41ef8d5a89470e0c32d8cfc870702ac0c3821f0bda1e1c45683830986133c6b44383915a1e1c0c380ad0e0209241658cfd1936046c3ac80ab043e17b411d83831ad2128c374806323390e0e0fa81f3030e087c1c1802919fa02b417a8c9b0236192431e80ab0bda1524294813d12d10e0e67e87870f324bf40c380ab043e17b405686891936046c1c1868c915b33f43c381870156087c0f981f508fe00a4022888984ce33e2346c0450d19)) (q (ReplayFast.packedGroup 6 0x98c6418c9518f2190c31e86471022203440385fd1916324464985d903aa1eb4644867d0cda31aa0eac0031916176464a86430c7a1a340ea82ed1911075627a85c11909062600180b70df6190c32381891a364d6c8bf8ce31022203440385fd1a4e34b469785d903aa1a341a984f50b82348a1a9cd271a62190c31e8f2105db19f43cd866d18d107566938d310c8618f43d6871b1e4219f426d866d18a5062613482651a8e0bb40c4841908260ebc92c91828313190c1768d5122fe339c10c86fb043e1b3c20b86471aaa062440686ed1a96180c6a987cd08ee176c3e086cb03a90bb637d821f26be204498e41d58fca28c438f86ba831311fc03e8811194202ac6a6804d0092333a05bd2f11a664be468d402b9a1a000c01580b7031232e46814189881a18f441386cf05621f7411a40b78c92190c1a983c10ec606242a080b683131d8c27681890fc6201c3ff81d519860ac40069350816f13b43b18d7f000604c41e082ed1b1619241a9863d0c86191c66384b7031215149a58d2b0bda09a40df80b71ac51d8e37d8fcd05ca007403c8787048d17b602b8cb11b2a042c79591788a8b330c02784a3001a45dc6c58cdd0b8635c2276c6430eb20f041a9864909da1506274856c89db0d4c27642ed83ea0adc17681330a1201342a280d889db192432187590ae10bb615b82ed01ae01342a0850883ab34ac6ca8269100e358a0c4c6cf0006105c3238189043e0d4c1e086fb18ea12dc0ea880722fe20346498c790f9a017c2768395234e46341238c87003a222416586f1119e1aec64788df0e3e24c43b144ed800607544038c930312203464887c10c8645fc63c81310c8e17f41e084b706a613b403e87ef190d07560c483c100060d4c098864703aa31e403c83b722ae13b68bb8ca70c92190c86d856c83ab062437d83530c92190c0ea91a7048e0b942b841d582ea1034209863d082e4d141de4189800604c46458c7f0312075463b84ed1906340c1288cc30b864c22276cc7918ee322c0dd8c7f0c86104c20b8647100e17f41e18c93073e17640f38af083ab000c0c48c7918fe04c464586430826105c32384ed1a06201c2fe83c319260e7c2ec8c288313000c0c481d51a0613b60278cc283ab000c0988c8b100e075427685ed190a20342e08c908bdb07cc02883df02d113b6321864703e243340d6807b0bf10626001840d0c7a062425193471a05128e0298cc28313000c642800302624d3a015cd0d03121b6c158802b118e04c46618053009e128c6b68cd91b19128e2518cdf0b823352251c5c30b8a35ca0c4c1891a1d0d4e46c807509d906260018cd709460624006807519760d4c084810b05da32ba1a9c1310056000c66b85ed1a22128c6c4818900fa35f42eb84c91a5200c40df805923550626098802b0006335c2f68d11094634a40188d89037e016432186472306364c2fe83530312212404584b7099225246be41898bb206fc02c911510b221ac8828d7d1732469c16582e3072a32ec437818886a7000c66b84a302120d4c65d810b022632bc6c182b70a82035a2f6c1f30c86191c0f88079076e0eb485d85f9036513b60968352894709b467c402b800600ac27684a319ed13b664185ed191900ae0018cbf0262330c158804f0096003401580531f9a13b43d88fe118f6000c65f8cc11a0a015c64b8d891ac232bc6b784d5039202a4085808b1f4a21246be885923962e6264bc27519a6355c2e18d5c89db32fc0068fcd19dd04c6001840d082e04c467d84ed0db6330c158804f046a0e344058cbf11b2325a65fccbf191a31fc12f8c82992f192409884ed198600343218c969a0b358c13a8d909983331413a8cc089db33ec09880030c92190c68188d91a0a320c2f684ed19193416098800319f6340c46c86490c8634142768cf69a0b04c40018cfb1a0623643248643094613b61e084ed0ad1340e6828c7d18fe09446414cfb8262000c67d88111a0533ee206863d0db633ea681c6490c86335c46c8c970c8619248858cd685db07d41764cfb8562231c4134cef8c86192446c856c99d701449954cd799de335c646413199d616746848d0f19f61b6c66182b1009e04c4408880b26a104c60fa81f321b2340c6858cc904ea3404463813099f7343c67d8d071a1d3426687800d19863422683c8111a0d32ee662826d19753446679826d19c5343e0018c7a99d7000c63d87b11a121b6c66182b1009e08d41a783e9081a105c1c6880b1a0209d46854cbf997e33aa684ccfb102213fc683c3c11a0b3414134825d1a31341669a82531a3d33ee67c826d1a1533de6b0826d1a3d128e13a84a299df33bc69f82531a5133be130826d1a3133ae6b082611a69335e63f825518f932fe13a825d1a7d17b6135827518f9128e64682691a510f063d786fb0d190d4e0fa81f105c6041a197c1d301350bb615b80d080ab1b6c15e823680070cbc251800300da07c43d783c1043e0edc37d85ed0d1a340c28280551a1244f4176400389460cbc1a98003197e0f061e08cfa997f318c02181f3081a104c20b806f0df646341de87ff071605c21a9c0030826105c25183c119f6087c03786fb0bda46341de8805197d0cbe1e08cfb00de000c67e80ab065e0d4a1e0c0031a02095c12883c0999f33442e18d488947000c6808d0b04d609c41e0ccf918c633f2001c00303be) (q (ReplayFast.packedGroup 6 0x44cc64d4d6d8fba429c2198c81104e1d3431e8c6f065a0f3466a4d6b8e36143a6b4c3eb1ad20d543ee8433071a0e2c0a98bdf08460c540fe887b11463204413872d0ca2319405d92b1175e0af41588e4a9ad333d43ee843318562f7c6b48baf01723204413872d1a5a355a6b4c31508461f748538c65072e219c4628d67879a116262ec57f18b9359614587e8925f24bc49387309ac7349c1cb4d6182a607f266ac42318ca33546aed1c1072d355e3288d56997f20ac1c7872d197d356e20882c69ab3108c22c4d5788460e5c9618ba29aab1d2c2384d5388460e5a0eec1dd04253546144841a9a9f129c2b54d4d890e14da6a1c6650eda350a6a5c62903d5352643383211a89351e112838e9a8b231422e4d43820a4b12687c2231a1d35060ca88ce9a7f1cb476f47df850e106a117c431045e1f7c1c54d3d8cc24b1269dc19123dd34e6035809e9a6f08bc3ef838e9a6b428c4434d33868a1eea081c103228534c6221820a820307cc1ab909c81f7040407d4d2f845a059c1c74d2da56234ae451887a9a5301e412440af866a32c40574d2790ee1172692c193119d348e84b820a9a3f02d49584ca38c3e328a68dc38d07164cd420d40fb81f600a268cc4811a813446287853d0a191f361ac87cc926b0e2c1c6804f046d02be1418431126a0bfc76f82c1043e02bc03a8cad045a3abc84e86af1a1f0d5c0144d0d8862427485583590d75342e43a9095041533e617d8cf905fd34267be8f2104aa3cda683cea11d3e09547534d05887a10e45a04d03862a0c845b84cfb80963ada67ac43b19e933e603a918c99ef21dc22f4cf588722ee2679c359083533c623e847f0a0d33066608390874f12041d34cef98e643da64fcc9f200522462188377112133b6037824499d30d2c7a94ce781620a3a672c32d06422eb2671c3770835337e496869299bb19641054cdb889a106a66cc17503d1335e143872a99ab10ec21c8bdf213e30aa669c04b1c8933460c286590411333e1ec845e998f1aec65d8cc584860eea660c415058d32fe112829e99771fcc3fb86ba99731d943b486ba996f19842b64cb188620cd41178caf85060b02655c59b0f69329e05e92dc9947129c2ff4ca18ece1dac35d4c99888643e245dc4b911750e7e281839e992f1c1c7ee4c9580c646c2429c44910a512ae37284aa99270c549ab4c918b764ad2647c42f2545323632c92e8912b043444a454f8ca2153a645c427245d322636990d2990f019c7594c85806e44221d4c14b0751320e2148746920f1974483467d8cba19f2640c4330ec51c7e326871e89db01c42764c7f807e443a63ec07b265122a637c88a88573012c15c44e380f6138a63cc44923750b4e3be86ef05a61c843ae48cf8cca233a26fc6dd09bd31de23f8ca098eb014c7374bcd89fa2f324a4c07d1291314e22492d095e315ec33a436f86de0a6a504d1c10e8d268e22d88770e8d241e28a85930ad92366210832108b1233e2278105042d231e32a8672915b0694913467d8c9a164c33e45e18bc20822444c3cd08bd21be32c817f041121ae07b813890b7183c33b4859864a2472429c33d08d9213e06e820a8fdf19943f2c0f721311e1e0c9844d07711d8e3ee88248e8710bc22492a28e7b0bec17f80af24811c7e28a85930a9919262bf81208bdb1d5423844058b2a474a1cbc0bb03fd0b5e21c830904fa1164202839705ad15160249187236913b62758ca485771b6c15d823689bf014424c44ab8d7e241a1e1c6d30c010e7e37d8fc30b561c72176c07b0bee0bb21a9c07b05db17ac98941898b22452a05bc01d225900b60b1815b148d00ae36184888007343401580031a1e282405b8055015601f40018d0f016e01540558a0900ea00b205bc0b71a9e09b468d40b784e64c2a016cd0f0c92190c2b887230006105c3238a090e0202dc871818904e609946be8cc519e634a423b805d02221b6c02a80ab195e0074006802d0152448c11c823706fe0e041488cdb0f9a06dc0a283af0596039442d885d10a620d446f884d261a1a64655808b0a4235bc25b90d48313000c05b84df19ce352c6a7932504da1ba468d84a10db6015447280ab0d12328c427800d005a022c99181b719a102de05b827504e6351a05bd3071a9d000e206863d268a0bb405b8055015600343678239000631ec0c48d5504de09646b28d4311121bec1ef84ec85db000c05b805518f602ac03c82ed111202ac03d86490c8601cc2b84189800602dc02a8c7b01560d4c6738c9904de09646748ce511121bec03e807519ea06246768cb719e21324073435386a6105c20986fb078602dc36780550156003411c800318f61bec17686f50832104c17d86f910221c541f49265269a268a1a9c0b700aa02ac0068eb70d9e08e400e800318f6087432184170c8e06242fe83530ec222241c087cd0d761cf43a1868d23420f7c27684ab00ee4cec12c839f1a96176c61444ab815612ac03f44ed8832104c03a82ff048d0d4e36780b700aa02ac0068239003a000c63d821d0832104c20b8647077a0bb403a824705fe1c8c35d87d70f990bb617688ad1a650bb612c825d1a8d07562558508831302dc02a80ab001a3adc3678239003a204410e86cf081a105c323880b0f9a0e3435d873d0d1a18a499a40558096015205bc003016e1bec0c48c8118fa098c641917f0006) (ReplayFast.packedGroup 6 0x392a6abc7dd26364c5c8b38433006e4794413872925da35d46b78d051ab223144338d569adf35d4726810924b24c746cd8d6f1c854bb601b931725d94c765a68afd02fa305298dc109006e035c98cc6511ae14c5e8ce9315888e4a02989c15b1b454c3e2238339217d4a062199280a2cf4c3c8b35311890e393a987d19d1aa3111c6474ca99aa232a2985c42105394c262b884a70b654c1e006816aa60b10cc900882a8dbf43ec36f51bf871a013c1c54ca9995246fa981c017001a035297fd20110494bf6011801501a14be60208fc2a5ef18a428852f381ba24f26bacd75182a0f4457e493d927a0c0a978c43908b14bbe2538d818cc2360287cc10521f133966728b93064a311a976c327063a2e4a945d28b05f933563888cd4a5d70a24944525fa4be0e8236fc3890dbe08da974c76f0ee21aea962c1a1033a00a295ad18300f20be2958c31d06562eb28c1d18305fd36fe6e78dc104aa36fa951c6510e961012943c651104d1ca605c80bb174502c60588728a4b3020c57e525790ce4b0a928c5bb0c954906210845c9e571984795522f910a48a643981cca44f15b42b5851b24a136162268d84a37f1b7c8df83888dbf0e2436f838ca41b01ec0d751ef91d223d429886330b9135de28a85950ada1d946bb4cdb86aa336a681cd0323de2f1285dc6590c1642ea900c38b0db624d28fdc63b0c6e1c0c2b351e58ca247928f7c31506162e4a8f2c74b1055467621987dd104a1cb45ef919d239710a405c830b04fa46c696182a19a560a828cec037175d464e03981a8a31709f414d5187a3a6151c8bcc04d228945be3318216a24718a438d881ca21302ec71e51058a4e31fa871c4492131428e2c281229fbb12bc2b34fb181ba252a76fcd2b05353a9e1358fea9c8b110c5b24d6b8b3635aa6c4c0b9175d35de2ca856d0ed21aec39d86dd0a8d346e43d88a3053d34367228dc51e6609847ad41e583de079431181b299ab1c1440a476390ee116a2f0c5b7070319642f04037a2120e0401b87630e9a1cb43aa8003060a0f141f58cd51a191d8e21887629a1b2bf46238c3b0106056c2bf80bb21fa33f62308122997f47ec0e84381a2de00dc1e2910907021cb43a687550006343466a8cbe870333f4141803708620b041c088249a1b0c9c1958c4699fb44248b7913d19021d5465f8037078a33f466a4cbf82122bf461d80830176370c7258fdd0082362249ed1a70ae122360c891f4815f02bc7d892571c0102be891826104da3e8201bd109015e32fc8b78d1b08621f74882882502023d74680829106c21d4c3a082b1056e0e3c78d8e4d0d9600dc115888d127a1f4c3e08f5f02d600540218d0d0dee454268dcd1b1aea35da68dc7dd050610c41aa844b1a3535de57e90e30d1310c43444cbf815e44240848737069920ee211874982b607f239ec2551e6502be2189179015e1a2684f863d00061cb43ee882a815f04248bc883b015e1a248848d7715fa3a9c60a46898506428c035806f05f102be41d9179221232fc4ff89fd0d12442465f89ff22f220ec080828302121f748538d2f0e7a1d340578edf195a1d2239ecc3b017627f44ff8109188e0cac72580d30e7a44d400b91838ee2463417c483ba2f2103c227844b22de20ec6bbcd75064e3d0a41dd10902122bf460a8d7716991a261aa8689032f065c41d437b882a0dec1605179a21244f47a1916f18920f6458a516fa212459e65f8c48a2871f74853513d864e0c445e2510987d24422896ce031fda094c7d9500388620ddc80151239bb209546f3511f82b64af2888c4992342013415f510f802a009c0b5510d889211aa885c4310fc21d4c4125109814a10c42359105881e10c43ee8c8105620e2a87ec0bb03f515062a085709aef020c0be83d11dea35dc6e250f98eda0bf2872c26f04e609647f950e387a23052870c10323e9436e254856aa1a716543dd47d78b721fc43eb87cca19749c48c550bb8b6e1782851c4311fba428a85cc6230bfd42ce25e8e1aa1474c9c04d509786aa0ee2819c4872091400e155841a9fc3084c03990989fbb010404d4fc98206083a7dfc6370c7615c2795c5150ae13ad62538eb38cc2159a6becd7d1be93a9e04183d11b893a86035809b001e041a74fd15d00da026a737ce6f04d2097478b4e6f9b8209446df4e459c8a097c12e8dce9c8b3cec13a8dc09c6722d443a4d978c4635fa6bbc43100da35dc04d4d9582a607aa6c9c6650206085c2b6819123c936467fa8df504d23eaa6c6c26b1e2d35de1168d768d13042484f810103ea000c34480290e5a033c6564d8b80de46323a4c7490ece1dac6864d89802e034a6c3c5c1206535be8ae8c5499630cd41418d6e8e931d246584d6f889e35ba6c2c7f9034a0ef26c1c079239936068f685fa9aff4aac862824500f217fa6becde504aa38ca6bdc439079e116a6bccf4119da37526bbc043071135d61ec83cd15e535ce1ab838a9ae310cc9394d6f8eda432a6b6c4330fba32043a289349ad310cc6aa47378e9a320239ad1c103f11a2e39b868b0e6935863308948997f35a45d78321084210cc3ee83eb017232fc6158355071a0e2c6b0822510f6228c14f872d104932fe1f587dd175e32fc462832108720f346ac4cbf81720c84210843310ce227c6ab8d61197d35a66b487dd214e31941f58d2f021202ec6b68c2b213e))))) (q (q (q (ReplayFast.packedGroup 6 0x9342fc53ab8cae211c103495da75625741848958a7570c8418a89b0a753320c58f53a7819600a29d2c6db23ad05461ab81508e531ca478d4107801e003408353a38afa30ba9d0c86703fd4e7e4338c82a73b3e1c3748f72a7371b6424853999e923ce41278f22822304440868d9aa72f32b40554ea59d4a4e54729810b1b954e5608781131b354e4e0389391808a027a9c7c88104113a967528e3502323682152c657054a08229c6c0c114b9338e1be8ce2a6f7059c0b281029fd73fac9bd825504da37c29bdcde104c23e9a7f5cfd31c52094c8024cc1886201340288cc09bcf4dec7f18feb04ea379a9bdd37b1c02097c6fb537b84c209748074703896a1ab42de45ef80ee1c0c05584b50bde158a84bc1950c4217ea595c07300ea425a539c2511e3129a653a830914d1298e531937b16d60c745394a63864e298a52bca57064e2caa52bca57061e296a595c31116554e2e8148e7d05323eba9c4c657087a4e1e33a888104154e16639820aa707110c9804bcb8b0615f45e543a3887e0e8a1fac657087a0fd29c0c6450ae14dfe460867694c70c3c18d8a62a6fb19542ee537b86220c1c5335379a63a4cae8c08cd0a62f03dc96952a9803200340b852a581ee4b5293bcc8310ee490268dc0c10e5e346c641526b889a1fba8cec43d16c91d1e060872f0e8d3a0e60692331d461f9493b8b6518564d941e4919d24d63a0c9268b149d070d440be8e83074149ae11d823d17be111c9354e83916a3a0a8ced24d233949de9198ea3067a46745d78c2b044e0f24217884507da3c6a8ced19d175e2c546159211844e0d449a951ff8c7a4aa400151f9a3f24c728c9c2430ee20bf27d8c16325624c72751c1f915591f9633284490fc93a0e43a8c8a9c8b1f3c4134d9d844e2fba6c4d27706d902de9ad80b70d75356600f9192943f392c6e1810b1d4522c677f82390db6209200fc01f0032041a05bc0b70046041a457c7530fb62092431ce711b3a098473f47958f920d7a1b7c427242109e606e92d483f300dc6068c6f065609e45b281f91892107c21e83d308b22314433836f0bda0e5c632436f865600dc60683d3175e089c1b741f984f22d94637832b006e3034213842f03f217b4632857f072e02ec43d88650246048404180df162a2f7c198844707da11a20fcc037181a2ebc4318279006e10bc42281f9088e30345d782271b1231bc1958109143e1cb468d92c283f300dc6068baf044e2d94637832b02122f7c1a48e451a3a07e213cc037181a1e5462483d3083e09e4637832b0bda31941cb8867118a1164457821517bd1e56224827918de0cac01b8c0d084e17b47d88c6484f300dc6068baf044e31bc19581091b121e54624834f07a63a0c13c8b1506de4ce41f2931686df362401b8c0d175e10946ac8a09118a319444f88b10ca20a7c995836e8f2b2ebc01b8c0d044e36243a18b150f2a09e6113832b01060f5c13c4bad885a48c2450c22717592266952846a90c700dc113842f1e5e21168ff927f10491e5672f914f1e5d09e6431829f1142229444c884504f21e5496e48638f161e4413c886325b939b61138f18943f10bc2389297104a035c31e91ff0fb61f548558e6b0ef21cbc7368a1f25d14dde2179375888a4cf29b9c3511aad0dc620f8370a61303749845371883e10845bf536f896201fa9b6c7f10b7217e29b5c7cf10252236081888d00514da62bc8122a6cf057495e5365888230aa41cc27d084a20e28d4c50123514c263309309196d4d8e1e58370a6c3187c2d945ed886a17b2659c43519654d7e21a841aa6bb157c8e94d57884e355c98e535b8042006c08343a587960e929abc43f243942d685a8c8aa6a7109c0ac92b119151f2e3e585bb06bd4d463a68ca9104947a631b91e8916f0d441e388b6a69f05d44674649863219229a6c7cf06e5358e2118d62a6971efc2af87b6a693219c98e534590ee4c727d8c0bb072e15fc43d88651f6204829a1c3d50ec6322a99fc6230ff2206a99ec3e308d1355e0b18d56a6771d2c4115339887230aa2a7c47d09024bf42a748f38ca223ca869c74b21a54cd60b18e36a6571f3c995533181ae392a479c7510fb6208a16dc65108e2209c39f875111e507e606f80b904fa07e443082db02421e1463751878ca21d2c28a9186a65b16dc2e542db84fa495c16d532b8e5a208a93dc6652453101c84c4049809247848da48af887631223a3d27b1a561d1a1b2c8b3115d07e62148867113e20e40fc836505352366914887885df10e446c40b185de02c21b1c3ff06c60a6a994c24105f14c9e1ad841aa64b0a0c85482c100964c8e36a8238a6430fec14d4e839d06453c7d948639132218a98fc7f9033646945cc90b8a1a71db4869531d884e058c0fe531b8872116a98bce79229e3eb20a7c14f06bd33462208cd0a5db219c0fe52b190f222cc1b65259867244ba8ced19d17ce0f5c579519d87a20f245725167a2ce2f9c1e98c14a2cf0f241e68bee9aaf42d41b84ce58022006404d4ca9858a0b040258efe8e7b008400980d28e531cf47ad403799ca0f7c0848037233a10cc6728355089632a46ab92b1262e0d3c72587290fba19449824ca99ade03440fa8ca89adf012c02483889aaf339401b8d569adb095472b4d5786aa0f7c6b64ce5a33a08543ee8433250e00dc98b8d5719ca4c6c0848729069e) (ReplayFast.packedGroup 6 0x3bba410d02504c63c822f7c82120c2411c266906289db02b42a286f7096e1c7474588050f6637d402284ed283617bc1318fb289db02b46fa80410a8a1bdc25b871d0f661eb402282c3100a004c00a8e8b1c0613b42f74fb3a056407425d90189c07151437b871d0f4e1ecc3d68e8b100e25142ad87f105fa168c2a986bb0e561044205846914c63fb41288fb29beb151437b84b70e3a1ecc74588051f7637d2056c5450dee12dc38e8805015a3ed470c87b31d163f146facdf51c06506c7e584d5200e09648154fcb9ff6095c80c4e03a08e13548314df58a8a1bdc38e87b31d1638847018257283637d270ccfcb1c3238c42668e269f973f2c26d84d5209d3f2e82b84d120d937961288de49f8b12dc24b8fbb9f7638c425f90569f7712ec2648e18815b20147da80ad1f1639ae25d8f6e9043208482b84b920d9208624d84c11cd517be7e58fd889db09441318ffd1fd102b67da8805015a3de42768820815b3ed43ff8805015a411c83185c120c902b64d285450dee12dc38e80710b4602844a293170ff21fc423f88070ffe02b40558fbb01f2159405284510f7617bc97048219f163dbc2668f848bdf17bc41090aa9f7702b437b84b70e3a168c09e40ad8dee12dc38e85a3015a241409491e910453ed62a284b7092d3b761578c7499f70abc67d4ead8a063ab276cc6f322513a2e4038f6091af14b401c88d7120539ae82784bb20c1367e78d8f3304a637126c3c03f045522869838e308a8b151445090810da61b3c38b86d50e32201c3ff8805190222bc47988230c9e361c1948e6b1b3e3a2c1e98fb49d1730040608577090e1cbc745904d1fb6405a6cfc3290b0220b4308905920da40ac7ec930705323f6c2d981351b3d39ae7358ba316f620b430883d3207539ae2438e6b07a62dfc416861120ad39ae243902f0c222eba6c3cd8716ee2e4c5c78611090e415481783671f81398e1138d1a9b0f361c3978c3e9b0f361c2438bed1876089c3088fd49b0f414c7e286111b39151645090810d9e1b5438c8d87190222bc4798beb171a30bc0b1822701821cbc76e85451cd5361e40287ff100e1c6436a86cf0da6228473183d31b0e3b6411388af1046193c5cd4d8787a620b46c3903a9f6b089c76c4e639cc620b46408ab717f13b667dd8fb50b823eda731cc81115e23cc5bc8bf50e5e4162693cd272111228684086d30d9e1c5c36a8719100e1ffc40288a09b0f361c81f4c4f86361162450cc81115e23cc411864f1142311c61e8bf1172a30d424382270c223f02450c8a117f62e7462783d302c6089c0608ed90a8a398a450c8a118170f4c60748a19816508c30888a0a8473eec2e08fb4981740bc7db8c0b044e121c5d24c0b890e300a450c8a11815508620384090bee25241dc541fa68a1162840c6cf0ffe505a7fecffd09763fea6f6c2511bdd37ae70284bb1c0d377e6f684bb1bd537766ee84bb1bbd2a9e8408a9f0aea2a9a840c5830afa313a82cd05921014a7e954929e953316042c38a98a83b04d4052541b92921fe48d353079fb209a481d507d80324c1a82cd07d0b824162a0cc1fb1fa323fc3384fcb9fa212ec7e55417885e20928e1c655257a470c338541582fa1104152541387da448aa08d1810411503e645918110dd440e2cc9102a81b0c8c920540b8fba4f72a04c79d1086244aa03c42f1aa9501639f90c0a5f3109c0fe503980ea437a80ad0390ad5404680a84d709964042975c233046a0034350918c915f10d44574d65825e4be2429c42d10a503fe07f92ea91571dbc6b244198832000c396840d05890b5e45582d683ef11d40fb4c1d80c63072504c42914114fce21193f2a003099c1279000a74310a49d08882a80737c487254018ff217e29ffc43b08722ef29fec42903fd4fee0cd919ea7f314549d653f78c22181c50753f58c52188c25a4b8599062e129f9c76303fd05460b28150a7e337f41298fe6a7df195c32a8b62a7db037c9c153eb8cae29829f4c43d10dd445e21e9116a7cf25242b54d3181be34c29f2c6610bf54e0631f9380a78b01ec25a4da1802e00340684a1fa71e19d208bc65710ea219c84a890f0416045433a4111943e04446d081171c6940e665b84b4a03718449e243b7876e17e2146c28d0e55405680a84bf2035403681c90271bfe09d48064cc19982124a865c6bb050e432a9f1c42321e54f0670a93c11c5138067008df9097a37ea9f0c6a109694f7e21481fca7bb10cc41553db86162e5a9ecc31506422dd29ebc611186d4f56207840707154f4e33b90ef08bd4f460a4816aa79f093c1328dee8583087416053cd8c52143a897c42b225d4f2e20a835519f14f2672c8e530a4e393a7a5cdc31e96098479853c789521c2266dc1f119b5268e21489a2a78b184c5264fdd92d215d44b34df38cc23f726f3cdf31bcd4f0e21181fe8583088416053bfa77e38549e0c4bd1c394efe26584d720854ef65548575154105462dd8150a777435424888370dba0e3a81cd03904de09c471450399c1609cc81c4a6994d22a429dccc3f01762a5a9dbc6130c0e2bea9daca7114f60c2454b4cc180a633029d9c44317790dee218837aa76310a418d8a08a75f10cc96f882aa1cb3ebc7f482531bfd37ce8728df304b609c46f44df3a1ca37cc12b8e0ca75b19442a34df1a75a37c41278de0a75b099412c8fa6849b)) (q (ReplayFast.packedGroup 6 0x12dc00e80151b0e0fb46524d87803a005405049ff889246e2398d2490e611df60ca85fa8e631cc43be861113fd3296a0e809e98e30f9c8974a7f888e4472515c343249925be1a180a48e631df405684b708fe007400a847d12a2027c09a8731145625bc53f84bb1eae115c7a34a7f9eaa115c7a24a2b896e02b400e80151db6027c3be86af0d4e11fc38e88070b6217fc515496f8efa11fc23e8e6b1ef11cc64b7847f0e62134c7ba496f88fa12ec2638f6892a31df44a8847f097613347b8495188fe11f43be8f6509823d8a3bec4b70d5e1a9c00a877d047208dc4a887370e39254623e8f6712a212f47c3495188fe3dca3bec47f1ee6005400e84b7015a027c23e877d12a229fc09a9027097a404a4a8c77d002a007425b80ad013e1abc353848108fa1c744b78951096e1a9c357871d002a0074056809f08fa329409a8e890b560b0c73e90131bba40a24b7c4b70d4e1abc38e877d002a0074056809f12de329409a8e89271525be05684b70d5e0074240847d12a3254409487a92029254680f84b920251df625b86af0d4e1df44b78e8912a125be23e8f87097a3d9a3bec305003a02b425b848108fa1df453f8ca5058625bc6c3905120ee3a5429690b7137525be23f847d12de12f470c829720a525be7e9829520ed1df63be84b70d4e3a2c4a8c015003a02b425b80a10d5e11fc23e896f097225446ef824f07ca46347fb496f8d5e0074790824f04c63ffc63890348efb1df44b783050f75377e7e08263205d25be25b877d002a00744b780ac9bbb14b44dd477d88fa361c18280ad096e1abc353801d0e3a29fc3be8ca50585361e25e82671f811df67e9907720f20a543be89c294ff29fc82484bd20cd29fe26184b920a125be2d1809e92574c744f5483f947e13564168a06815b388c05684c909a91cc623f847d1ec502b6056877514fe1a9c013801508fa377470a896f0f5a1ecc3d38c811c5637fc716823902e21b1c3908de11b5e0a54398892b107e361c131836b1c1620347174ddd88fe11f40568a7f0d4e005470d87ad0f66377c6408239101a37746f58dfb0976098c6fc4dfb84c637ea70dc47f08fa415425d84c71c2d377e9248a2b015a29fc35786a708fe007400a847d09061eb46408823047218dc6ee85f91f2a201c8c68deb04a2377a53fce1b1c3925be23f847d278102b671180ad20b2492423f84bb09a6387c3ff905b145502b692480ad0ba628ac71140ad946211fc2418a7f249241648308e1d08fa11fc9df8e2920c602b4832859712dd419651f882d140e10bc9435063890e28a2830c6a70d5e12dc23f90590976134c38e8e1e945718443048a2aa0b711fc2418a7ea0b311f46e3496f83f225ba82bc0bb1375415670884d31c3d410e05d8a2889ab11f423f84d51ec5388e23f847d1ece3dcc25f8dcc9c3b11fc23e90431c2a387425c8e22a08711fc23e9055098a1344821505588fe11f482484bf20b5287e32b8441143d3ff638d85069f2b11fc241940088e7113c84c43a78cba0e9a1cec65d0c95002623f8f791ffa12dc35786a708e6007400a84bf09763e147c58dd5015a202c4088f9f1f3a3d8436487c11d163a2404f80a122ca3e647ca812b036a3bf4755805f073a176c004504788fe11f48238f6309863da2823c4b9099e3dd281fc47f08fa3dbc25c8f789ff7056c7644e1b9ff611fc23e8e1aa057135c8594e1b9c3638442608e129c37133425d8e1a9ff713547fd4d198eda19940828d18894310ac25050258b3a405a80ec0bb2431405e23f84810cca405a80cc87911ee172a80bc0f70ad14046215846c931b1954518496b8c0e28b43098587131a02644b54a1da0222874511860f0b0e262c04c8968a02315ec2be8a2d12e6183c04c89949ffb11f47b74ffb88fe11f426d84c92081038e07184cf16a90eae1d591d49ed71a8435587569d0f01bc4a34e018cbe1a022ecd0111c01175e3638e868bab175477c85d91eed17562eb85d51df53b467b58ec30b823b427b5c5c50b863daa7f6d0d5019a31d2469c4b911a644127edc4fd0da62412710c64f1c413f560298c7725cd3f2e0f180a0865f01b41974fc589d604d49c948bb80c6043c45d4933875a24ca7ddc06323793a1e01c8e868003248448f90bd222a0002678c71b19e13396672816e9f6b203c235475f809e1d7a7d9c13501453a363bc8a3e9d171bd48e74e898f5a1c72399c7210eee1cca44bc897047d17a68d385e912913a1e29684889c6344548de4e278fea17e2710c42f104d386670c84bd098e3a2270cce8709a63a32701c06f272112861f49258800312e429386c709420004244477b8ef61c8414c8732952b29bc18d8a949beb36fc13682611e2d23660ad88d90e91379632691549b2310b419f846c904310f432b90f28d9710cc32792728beb197c2248212845705f487b83cb245d00ee01d86cb045513b60368043234502b625b85450dee201438e80ad002a003400984ed008e2084a0d8249231a17d465d87ad0f4e0a2c86090e690433a2c05684ed008e201c02985ee8beb17d44109063098a41b2410c4c909b641822face311c4e130471045ef9b2209746f244ed815a004c00a85450dee12dc38e8e8b0ffe20142768e19008601142f7894528361fc42fa8cb92196489c35d882102521ebc05188ab020e314c1a2482190423f2c266907f0b8e) (q (ReplayFast.packedGroup 6 0x42824cfc7a5252d261e309898692ff19c4486890f212a219c4cf931d12fd267e645899f21ee277270cc449217d278e07a88ac937b278c11389bc9bbb3f742be85831415050e23f801d002a11f4678871b0286142a088c1111bba02ac23f847d145238648c290d10aea286c80b8e1b0f520d0c89985070132320430f8d8692df0f9c4b750d1a3461efc38d8a1b015a202c51480150046320482780d913d63d1c4e480c121a1468e3538015068208dc4e48c811e42089c4f5518581561e843d28ddd14521a9c013801d002a008c3b689d923e61d344e480d9046e03041838e611cfe09547384e199bba28a400a802312f202ec06980ab1bba04448c287a5145225e42be8e7b015646144bc874d13920c2c70c51859bba28a44bc857d022200540118c8101a627ac7a380bb21a3058c71e5061885a48b46c84e198eda27623d3c59b1435176670c8c8a822302ac3b681108abf184c6f04111815641843d18c810f561e9c2b98ddd08fe005423e80230b36168c2af80d312f2286c056811121a2203c0f1904f14c61762088c01d002a027408850d1943602b430290d10c464b548d150d1803a1abc8689184a3474fbc338890f10ce24aa8c2c01d002a027c6f3506181561eac3d18ddd002a008c2cd85a30abe034c0529417003a005404f880f022241828b2c31d044e3982894c979062227626eec0ab0b2a3774055447381ea11ca88ec60519e1443e05a813c9fa7056c71b4a13887a5032404c6b50d4e19443ab464388761172055c0ab147d135623f848108fa476c3aa85468263502433b40ab8262135408486430155135605586af0d6a1dcc098916509aa11fc013801d090211f44bc80f923b615a42a486530cc2197405a80cd146e20240d589af1462266c0bf910f2239202630286291392286c21485811fa207fa2aec89711c90bde2c08575144502ae35a86af0156197451b86610c6e1dcc098916509aa0bdc2ae92211ae211fc23e8f851ede3de450986291b0d157635786b50ee602ac31b865d146e0bdc09889691f090bde35a86a7107e487c7ca40ab8d5e1ad43b9813108fe12042b482f705d203e405590a10c9e28dc89490bf107d04c626a855d10123f4c33d8593214210340558131105141e623f847d20f1460e4bc8a291336056c87e4fd389aa1ad435787730aba3f4c8c184470d4e487c217918508d6203ca0b5183888e10bc328846d08e204c48504fd3946e15cc8c185911fa5460e41f9129101315cc2d08a370b3a20247e9c83f0012286a404c6af0d6a1dcc19b844709aa157410a859d0b42323c23f8027003a120c217862b267a11a44048fd28e8f10a43a34eef82b63bba8b2c47f0902199408285689ff734d410544d5815a135450d8731146e11fc23e85910a12190c04c910f133632963098ffa8c87120423e86430eaa4eb2321c48108fa4bf4328854889ab1ad435787730e6228dc53f86432252008c00a80d30d6a1a9c51f8a2912f2135405d921f0eae32944e45129804600540698a2912f202ec72f496992d225cc2be8a2294ff02b450d46438d5e1ad43b980f9042a11fc00e8015090211f4011859d225214242b491db0132190c330910f22ca04f406c82832346111c53f90b1085a0eac8c151a3802a008c06c801d234601546c3843505061f7484f8391081e460a8d1c43528164c928b2c47d0d5e1ad43b980f908fe16748ed850901321a9c10a84810ad2198419b83330eae502c6c349d193a225ca899c47f08fa167428549698af625a2823d04708fe11f47b28f71097a3df2894c47f08fa1674283511d82b63ae2882c42310412a9e7e8931c8bc306142f0400988fa00247b74a99954e15ec54c505d88fe11f482e904b097a384e2658e12a0bb11fc23e904120564172877c74902b632fa85bc8ed122542ce307888127d1425e06e857327114206877845aa0ff4e7c487454fa05e17b42a75079a5f631ea83bc42320db184c33888ff0e91419e1298f20a0cb057411550638ce223fc6455061815a404c4b34881910219c282dc443281d41660c188d8a0ab0f44908505382b20732828c70d0f3d1df623f84830c46198c3be504f886a1d344125049886a48e281ac43b08b140be2d58ddd8ca23772814c0c11c6d407e98e9015a4aa1732809c71b265d401630a8fff811207427fec4871d853f4e0d486029f2b1d5c94b4f47804e00540b8436586ca0db2657c74d195d24d63ee89349d2b11249404e7d8fba39be219838c9cd712fc6e74e2f890211f43aa80cd216d38b633190969c5721dc0fe4e29a09e14b47494e238b463e1270ec35507b611141dc4e1b8e361efa004c47f1ef2002425e8f909c3323fc33b4e15941603044db4a138972284c50bca0b0af6285a4b4c58712d1262e0ad898a9c1737541298f409b3f3e2c7b785c31da9283e7378d9e92d702b4507847f08fa19cc33a85730a124fdc23f847d0ae63ff44b54dfb8cae26ba507ca0f27ee231a6fcc175210d37ae98d89f69bc3056ca0c4ddf8b36141a6eec48108fa4aba398d26f015a377c33e8a0b1bbe02b46ee89670cba005401185210176034c64d87309bbf193c8814ddd8cba1ad4357847f090216842b483a701f21dca6c3ca31135e281c4f5899b087a503a652c72f1cb102ae00e8015226602aa4e8c9a901be27424a8c267049e4012398c64f214102b63988951015a) (ReplayFast.packedGroup 6 0x7fa398c2830d691abe07a92d48b3318a4004454fa1a20022013c01d0a9e20fa004c0091282166451b801d107e008c00a854f01a6009c0b586af226638da2ccc65d0c9e1cc400490a10d06226483c8599143525a62c3832d27a5256e055847f090219cc33b86530ae6159a4a0c027002a05ac3578ed4926b161c33b4887941a243a404c28306660bfa35cc41f0d71135633284d48d730f5422d46b5889e481a26ac0ab08fe120407b8570874f198c2394009804e00540b583a7146e135400e847d001220fc8178a290d5e3ff2004c00909a91abe0ad899a874f1354056924b015619ec1d346a7803a281a26ac4d514360074055847f0902167475a86871ae2361a05bc47f015616742b580f901ba120475a8dfb0d4e243484a80b7135d1a9e339860512d513568128a1a801340fc00440b78416110c4ec401d816e00744a08a370d4e135419e8dfb135e49349bb899b13ee184c44090f68d4f256c51f8941146e15ec05b801d1c5e28a226ac7e5016f02dc4bc41dd83ba443205bc95b003a10b44a08a3701561ad435786a708fe1ae426a88870bda25a46fd899b101202dc7df8613246235c44bf480990120072443c88709aa256c00e8941146e02ac23f8027002a1204011899b0bda034c0b5918310ce184c0ad890f0ce2194c4c68567226616cc30f8e3e910f256c4a08a37015611fc2b991c912d113563a1801d09aa2026198880889ab276435786b50d721a9c05b8941146e256c00e88870ae613544b4488792b6250451b898b1352110c6fd89d10416221c432801d0bda288c18880bb1269262e4a08a371bf626bc18c8941146e161c00e844301be082c4438865024217b482143db888a0f6a4c3cf3f1f2e0b5475441e581ba02ac23f81e492f711246c8495b803a0cfc3538015014a0fa411c874d20c115262d7854890130074216937501561abc223828319f107962d1856a81ab21a4338401d928228dc404940703ca265406a8573015611fc00e80150902026c4c3895b0ca627246fd857112f2346406e91291239256e338890f10ce262c4bd895b1bc1261e3029013130d20264a08a37132a079406a85731012266c3098a3f015611fc2408979139227ac42c89bb20c5202664088091ae126ee32992c6932b03542d18994931710a4641898b03f9265606a8597132926de2148748930f18140568986932b1f9435a86a70eae250451b81e501aa15cc4cd842f1902184c6fd923112fd0f6e1ed908c932335f44b9c25304da40224b3ce0b1e5d0ea61d4841a926b25cc4e881209133007400a85010139196e92b890e89073ee4241826304ce093c7f94483a02e094475342f78e36206a0f2c74303ca1abc35a86b90d4e0bdc9268339016e03543d880ab08fe3efc94b42f787da079421788990149079606a924d026a1a9c013801d085e0f841f68c8f0e86103c0f289351e8d050e07c82fc81ab11fc23e848301aa050c04c86290a11050e0a180d5024b323c1f692a681ab272406a80ab08fe11f44c882f70906035409292fc8a931c6c3de412588fe02ac2b580dd09023ad48e4847d016a049428585490e3628b44d493a119191526a03899485ef03543ba82f7090602d424080ab08fe3ad48e4856b01ba4ff44ee88748907286c0a186af0d4e1c7482342f7890211f42a488090a95050ea0380d5928228dc055847f0286035434382f7090610bc413880b14fd0bde17b8a168907250451b814301aa37741a18fa281ab120c7bf814301aa1ad45248a1b015a204405240d582861ad43538027003a0054011865b0eae3e8c1a183391986035404f91f31e42417470a8e748cb7120c0a180ab08fe11f482f9073209a41bc25e8967136e3e8c32d9022936f1a9c013801d002a008c19b91f3046e327a4b3ca0b136e005401180d52282259a241c72d015611fc343929682871a9c00a8a1d028608dc790414389061ad435381430eae28740558015004626ec06c89bd20e641bc748877f144603044e149bd8d6a1a9c0a18757143a26ec23e847f0906142c4de878b147d26f60559071137a1de44e149bd802a008c14c82951d1e408409780d48907250451b8a1d02863e5423e847f0a12476479086b50d4e1d5c0558483252e3204a0b89bb0c6e1ffc2fc89bd0c0e41a4746906a9377005423e802320ea036471489bb1d253e560a186b50d4e1d5c40594168287050c1a18fb492b7415c4ad48d78d8e235a50ec47f01561a1c35a86a7002a008c06c8a1d1f29277684a89dc943b447450e83431f4614140a049dd93ba266a88ec47f015615ac24085670cca250451b86b50d5e1a9c35c8969016e0ce47dac71b1f4702ac3de4a1d88fa11fc284850723b2250451b8a1d19e225a250ec0ab090211fc2b58eb508fa14244a08a37004e007400a802301f204a48f99399223a28724ddc29913752506055873108fe12047d1867b1281384626184dd1c213e8e05583a71c4210bc39886792142104c7da49dd935e323451841119e424f3c9f840ab822228dc4ee864d22aa02aa4eecfa313b93eb632791529f47044451b864f0222492c51b4ddb9f463eb412c8ddaa02f3f8c12a900e9ceb39d412a8e8e93bb044451b80150046034c80b89dd226728a405d8978a02f25e45148111146e1cc43129016a1a3189c39850178af2286a7eec5b702b64adc45e49dd8e62394c33d86791936)))) (q (q (ReplayFast.packedGroup 6 0x18444fc4fc9947620b450149ef884e0e5a4edc9ef13be0f344ed4e51864e0c744da4c9f894e327a4b8c43b13a9034e0098021060a3f244b88e5101a5395e72a8e4f09a6395a7f1c61d24860654969855b0bfd0c0e181834a93071b2c4c14fc9844208741828fc912e210d415f4fc98442087421782bf1e853ee63aa82c69f6b1d544fd4f8d9e96037c69a4f29843e087479e8f2904aa3e327d1c1d903c617f278cc3e5263d396630382a4852f02e405d89b8852b3c6472c82971c8e0a547254fa18cae43da7cac30908b11d8e211876310753dfe32b845b27e6230c46580b5212a2304105867501ba15cc09d4f4d861228226d3c6130ce527060ad8da692e33d344e08959064625c27a6c96314020c944da4f439e863d342038223043a0fa49414f4d9e86111c22289e7138a27cc4ea821f043a0c1c11e82271f413d2e32b8d309e870884111842f23fe106a793c67311fe4ff2436c86d1f4d3bd66fb82531fc539463aa8435058137d62db8cba9b7f184c7644db383e211247a54da782c625f26c9c64d1b2532be313867c93c337d46df8f3b04a63c924e0c321065a27024c1d23d2492004c31280250c4e05bc00d809d195e260c4f089651b4b020c6d14cafa492189c01286250026006c04e86b10c3612d4354849702de0874657897d02c63692657c21d195e05746d2cda51d8a12fc7614da59b5636a46d284bd1b6220444058da706ce36ca657c95f010a4c4a39ec013004203442f6873c93df0f241e989ee9937066c8d249cb884e4d0a4aec335195d0b3e4ae82cf139511964e284651e4e0424009802101a2326a539ca731de9326e10f821d1c8e39241288e4c88cb3c9c08486b10d52087c009801b043a3d347238e4919360c747a1825504a611941a78e571b3626942a88ead0f5e39447278e5311a639627a6c109002600840684f4b885e42aa793c0b913893c6614b8f2705263d3214bc299052e3c627a3d0671e6d1196222846521553d0e10f8f31043a3c6410f91130026006c1298dc322b2026c2a88f4903be3cce7a285c31d7d3bd610f821d1d773c6c799824f1e8529ce10f821d14e63cc21d2c35107493a9e31d872a9d230f1c9b94e8f883e0ca41e984589d1b01cc03d91da9d133a246dd8f0b03863aea744ce891b5a06f47724e89837206dc7044e7585fe272417c4c79806e2a722fac017001a034a1d4c661094e062216fc4490cbe3f842fa8c7903e210bc94c90bf08d60b7c1d44c7398e60822717c35507ba0e32714c15b0efa121c43d887911da23dc29886338c66172a70ac43b061249da705c44f237537ee14594049bd7165c8e94de182fe183c1524ddd81ee47d26e0c44f01ea083a6c9c65d0b261a0a6c3c60f118d35de05c91b09a93108c05c8d4927f932ce95e8cb310dd35be30f8d45894e4f9269cc2831a7134ee1418809066634e617c90a909020afa68cc3eb03d1343e243852e99ef42548434cf1a45e0822663d01503f932ee0b1901e997305fc85d4cb391ee2212650c3ad19d91f2637b87c90d75024604b80910051327e8f69156992b1fe40cd90b898831ba436184bd0e1d2cae14b80c293c305644f04a7f88661f7497f4a3f864233dc96146fd886a32cc45788290e821aea0b9c6fd10521c8c0b94a378e461bfc35d44619f063aa40898dd2823f047c23081fe946316dc32a85de945b195c9c786708d9f1b3c7444a298e020b941d58246801300248654a2380124eba50ec0091a1d286e004937a942f0024962488d80122232506c0091a75282e00490e085b7002416d4a0780124ba24fbc0091aed27ae0048d9293bb002491349d9801232e24e8c0091f91040e004810281f7002407d49c980124cca4e1c00924e126f60048cc69377002465049af801232ea4d4c00925c5266e00492e08e77002439d499580124b7a4c6c00924d1262e004913082e700240b946bb80121aea014c009005125fe19d82fc825704ac69c4979809e3ac2106c079041a0ed4866496b808a08e24adc047092525063c080e292570f1c98d489980de46da41fc6fb1b1520e609791748f4f20e44624117887a108c0ff8867022e35123bec15b03f51a9e196858721e51a7e004844b05060d5484f810103ea10646b7802916564ca22ccc0a919290a7e113829e8a9f002406393a689ab3bd46e281b71d8107969db81e48903002436d933288ff00448ad447d8f5a20920f2cc410c162bf205bc613159902b67a580ad1b9e096479d40ad84e6096c6e040ab87a60c6c22f403f87ba3bc2013c32708bd008e1948888803b0864366803f0d3d005619092408013002400e854f146e008c41f8a1b0b321e9c67840098a9e28dc01180271452007441f86a7002a26bc21e8dfb001202b430885750c4619c423e890d212a07941054023804600544d7854f016e11f42a78a370d4e02ac23f84810cc23ad484b8570816f008c00a854f016e28da011c54f146e286c056860512b6243c48c8867119a008a23eca37131a1a9c51889790846181c23e890f1232219c46683970046009c514447d92f2256c33880270afa28a2011c6a7001224ac211908907d610cc3ee8153071a0d544fb83cd1bd5005600a854f146d0056055848108fe19942b38573001213543be81f1003a005423e8023214219440698899107e1e9c5149133262122664c686a70cea108c48788672266) (q (ReplayFast.packedGroup 6 0x13f427c8dd31f1200bc12c81c51e7e022c4249115093e175403c917f22da3d7c1318f2c80f7016c369807b09f2163c3d98dd30786483a3d9ced300b601ec2c78f831d5200bc08987b31eee131490984f90da6204438e8f5f0f52407c41ecfa51f2d1ece68986f910223d7c12e82691e7e4524796458f90223d7c2c78dd319121bec377c25d1e7d163e369911a80f7016c75486d31da63e2403d8dd30786011c27e8bcd120a3ddc7cb847700c61bbc26d8917073e04d472e8f3f013e00d4054821b00da3bec2ea81451079136e1e186d309fa483a03dcf8900b63b4c01781c500f6132675486d309b61ecc48b84f51d1622a472e8f971eee13247e344db9d52015c0408f8308c2136c045884d117e22447bb88a90eea163c3368f9e9123015c0458849222a44ac7d28f3f22ee3e5a03dced31f120714017805b1d52015c04088911df601ec03c8f771e7e132446d846122f5236e369891709ea3a2c72e8fc71f2d22467698f89038a00bc02d808102ea079c7c4807f1e5a0464173c2531e7d0466754805701021bec03e8c891eee175423084c9235501fe0408f891d5233ec72e810b09ca01fc2ff85d50df62944644813880b73b4c08c800d00e601ac03b80751df6374c7bb8f3f036e00bc7fe8f2d04b23d4475b932305ce3e2475584c900b6236c76c4119a0463cb408c8f8905cf13e42f3418b9f963d7a08ccd1320463cb42728f7722da3cfc0298ed312d6374c01781c5099240bc7a88eb72646062c02dccfb1cba016c689825d01163d7c084811911220b9c7c144e589ca179a817d0231e5a25ac6e98d1322da096479f496b9a2645b479f805309fa1544050896b1ea20fac815c2571ebd408e7fe8f3f205646547a8902304ca374c023809ea04746547a884fd204540ae07c9038a04709946e94fbb9f763d7a7fec24f1ea215447fe501f8392070c7c4917d1da5154603581290aa13ff61298dd29f9320447af4fbb90223e2276ec80b1f352c1613a8dd28e6748947cb86e51ebe09ac7968c631f261ddc39984fb09de14047b68f771f0600060008c408e6709ac7968c631f2612dc9128f9709d613dc76e8c7509563e0c72e8291124214ac493873289d73e2438584b71eda13ac7bb85070dd204d47da8f3f244a3e5c5828f5f04d63cb46318f930956247c88a85c312463b4c1978efa960b2c140218fb8960b2c140ef8fb98b863b4a3aec06f008a3f3a275c4b709d63e0c3ae8f3f1f6b095412f8f2d1ebe11bc79ec5c11f351d7603886c3244a2e647cb82cb0f021b94071870f1cba247c485892d0b861d74769872103be3e4c7af80551e6309ac7964eab80e601dc2ea4e5182c617326f4c335215136ce008800d035d35b60f9898d08310906225833325ca090269dcc8b11fe361a691ca17119d0906225828305f2090421a8d23131a07cc9934d23886a112c141841921ba34ea660c42321e132de1f58e7c9937108c46188c5212a219c84381bb03f91e1618287849463181c51847338d7e1cca64cc4cf205529ae32b8c988f93088c3e44a3b87ca326a197c043065d28ce282889886d7130c7dd403b86d600ea4b5c6d512d526f622589bc83ef00f40fb49dd8cc22772501d39b198100264ec8008916f103c9e543f3883e22da1b1c3f306c528061f2933e93e714542cb8cb6802b10f400a49f1a10219ca4f2c4350eaa48da4eac9a1058310d416049ab880e1fba168c21f1e82087479782d105aa3d4c755812904a637524d3c099052e004c0128223043a05ac76a8a6b1381268614b821f043a3d04797824f1ea51e1610f821d1bb6093c1328de88eff087c7a0429794760a5c4ce86b70d621aa410f821d1f9210bc910923113aa1dcc4f9831323fe08f48558f3d1e621dfc3c284631e763cdc50785030e392676068897492bb15cc75a42c18e9a0b02069d0a51e7d03464ae82151b66260c0688ffd13420a5c06981171355034e4d08297021236cc06880d30442087405a80bb017226fc4ce89a6937f108c21e8657220a11740878d2293430a5c6d980d1044208744d08a010cae161c4df92cb136a10d44f280b501763ed416349e59b660a5c32b80d11402161c96589b5086a19d44878867044608740ff81fb084e054c53589de937f36cc4c180d11ff926764ce84351f7125760098025044608744ae84330fba0e2c1c883eb02d525766d980d1052e04240698fc912ba25c4501495d9406279c167c42302c6349a14bc983146503466d989830212004c10e8021059e0b5c068895d137e0a5c72889e50afa28924f2ce4b043a391c10f8e491ca61ecc6b649bf859e087416b81090026008406892a292bb0424009802101a2087401b89e5137e1cf605c8465844e391a16bc43512b90b3e084873d1b66260c80f82d725461194084821f052e289472482cf204627f401b89bf13e24ce44f29025878e2822811c109043e39241678e4b0afa394c3d58e5b05aa275216bd01f08ca36cc4c192a3052e408c51289d5193a0c2c2148c83123a219c847857d118a27f416b89f0a0470a5c4df89b1137226d42be83152116354a80fc221043a10d43a682c6a02f087c10e8e471ada39226d9cdb3085e111c8ff90aa9b67260c5198db3135636cc4ea810926b63d2c06f888310ce4b0c39e8e35017628942f689c49f1b02ec7c650158846349a809c3151f193ff67e481f89fe7) (ReplayFast.packedGroup 6 0x1fc27f84e900da3e2203fc0631ba61bec03f8f8901363cb43b08cb502323d7a04dc2691f9101fe0318dd3005e174c4a486fb00db1754027d17f009e34a2031c02f0ba628cc28189451f1213b42ea405d901a3e6a017c02f0063001c7b68811101a3cf47c4402f8df63d7c0178dd300c63aa402e8f8308c200c40038f6d09a2015c0198b991a523ddc77d81bd2355017602e802f1ba63d7c37d826904de3cb465a8f5080c700bc6e98f5f006240e202ec02f1ba63d7c02e8f7700622e6202ec4b7000e3db40178dd300663d7c37d849b00ba018c81c90df1a52091c7548efb259e06f40368461235501b627f81ed0bfe2b5c55d80df0b3a2942031c02f1ba6013e7af80319a2609a41378f2d1ea2013c75b932305c20de484e402f843e01bc02190df059600bc2768147065e12dc2788029021203ac7bb80a71d52018c8cd849e805f01bc86f82cb0df6362c2258d131dae3cb45198f8900863d7c10f8efb1de20ef40e0835b0052029c01784b70a0613c47c18f7700ce00c4754919500b7098c7a84031800e3db424f88dd11be238485e885d120231fc072857d0c3100be021821f00de1bec6c5835b005210547e191b524cd001e689800700a200c46e9807f1eee00bc7c786d322fa13f45e68f8922be3e6c02d8f3f0df63b5c1cf8e8700de09246c58f2d1f063d7c05084ed007e32541b384c10baa2fda02dc007005e3e3c8be8f890062374c27e807f1eee08ec03486f309da3bec2ea805b1ea215447ed84db130e3ecc0ef84a51ebe23941cc889680b7001c0178f8f049e3cb43b0902a805f00c46e9805b09ee01fc036802f1e5a099c7a8809b1cce3cfa04dc02f214901b60178f2d0062374c02d82671ea2001c028806b04aa04a479f809b03be1cca017c007005e0e1c7cd402f80b612dc03f8f770dd200c46e984fb1f1200bc77d892311c6249427b8f83130a15bc3cc8f9309463d42017c6e10062374c02d84b700fe3ddc374800700a2344c0a3806d03a64364053802f1e7e026c11b8239070a04244c5837908360ed41068ced1d520b2c99b402f800e097c0178f5e80ff00c46e983c309ce016c7c74031800e042c7c780311e5a1d847af8d1300a201fc77d8fd70ddd01fe003810b1f1e45f47c480311e5a1d847af81c90102344c0ba81ed04ba3cfc4bc807500fe04661378f5080630b9c003810b1f1e45f47c482691ebe00c48bf8efb037e09947a8919502321322085c10b04da4684796410b80b6001c245826d1e5a1d7c1b5407b84e63f347a8405b800e01ec7af802f1e5a09b412a8dd31d0e3cfa017c6e10ebd001e02d8f8f005e3d7c003807b84d62122003c02f1ebe001c02d8f8f09f62c12029c6e9038a3dda017c00700f63d4402d8f8f1da6344c2638f3f09ca374c27a802f1e5a014c37082ad25ce3f3c66982371eee01d403c8e5d054e132c7548efb1452042c0db883c89eb131c79f800709ca374c02d826d1f1d139602384fb03c63c7a263c05b1f1e4294370800700b63e3c130911b1ba512ae1368dd2838b1bac3728f3f1f2e01f47e64007800e374c02d8f8f038a0dae13a8f5e838b016c7c78ed31f12001c6e9826d1e5a014c65e81158b8a3e6a003cf89022a3cb40038f7700b63e3c37484c70d8a01ec7a8826b1ebe071447189250e1e095479f92251f2e1e042558f83030e3e4a0e2c05b1f1e1ba4023807b1ea2248c77d8edb18aa13dc094809f9f060dac7544007822a3cb402d8f8f00f63d4402384e7038a001c1358f5e800f01c404f81290142095479f92251ac225240038fa2898f011c03d8f5100b63e3c25b84c709b23ddc7c181c580e204d404f41159f1201ec7a8805b1f1e045426384d91eee3f147c141159f12045427a8f76822b01ec7a88c631f261b846698e5d022a011c11b829100b63e3c0e28f830f1a1ba435f870f1242249c34541c580b63e3c37486e100f63d446698e5d008e3b4c27b81350256380c04f8ea91e7e01b410d8c1d1df50456290852b21aa13dc7c1407b80b63e3c2728f2d00f613e47bb86e9022a174c0e28f89098e213427b8f830f321b0424e41c5838a3aa403d806b09ca3cb4029805b10a23e3a08ac05b1f1e1394796805300f60714754806b022a214627d818b84e2062a360c8e3124a26147cd846f10a1045602d8f8f00f6213427b8f830f3213e47bb8f89098e1ba40e28ea909ca3cb4029889108de3e6c360870f123e44546438efb18aa0764499811491233e3c428c2711ebd213627288498bce3cb227cc07b09ca3cb427ac6e10c0101ee03d8dd289cb016c1338f8e838b016c7c781c505a7099c79641c58dc2014c06e830500b63e3c689807b1ba607140378fd51d5e3ddc38080631f2e139425b91bd01ce237c72e893100aa0b4c7c944e5a1aa380c7f6927c838b016c7c7811584b63cfa03dc05b04e63e3a02dc07b1ea2016c7bb83c31ba6139427c405b80f63d4402d8ea91da604547c1891709ea397401a81c5179a43546e984f984ca3cb20e2c9171cba02a408684f50da6148429e8f93165621444968e8b05a63e5a08ac05b1d52018c03d8f510da63b4c08a84f9038a1ece0238496838b3b4c03d8f5100b63aa4031811509f2374c26282591e7e0714408858f84de3d7a0e2c05b00f615cc09f8dd31ea23aa408a8ed31a263e240e28265149a3cb40f380531fad13e624d8d13096e))) (q (ReplayFast.packedGroup 6 0x1c7b680051f1e1b0c68980171f9a3e5c37287771f9e012c72e8b550bad00be0028f8f1ebe1ccc5824017800a3e3c0038f6d1a26005c006807500de01f47548dd31eee09d47af82ad005e0abc1538e5d1452018c2eb402f855a08cc11b83770d421a8c16e8247051e0eaa015c0071eda00147c786c31a2600bc6e9803304e609d4130826d1ea23d7c79f8f2d007200f47c1800f1f26014c3878921217a00ac2eb85211cba012c157813326063f3a029cd13000a3e3c1398f5104ea3d7c1308f3f04da3cb40078f930f163e7a007c6db0562330c11a800f001a0df41bb91c705ba1aac14783ab048900f60028f8f04da3cb41308f3f04e63d4401e87810f1a3e5c7c9807b001a330a01ec0531eee00147c782731ea200e40038f6d00661b0c0718c411cba248401e90bd0b163e4a029c0051f1e09d47af82731ea200e41368f2d04c23cfc0038f6d0d86344c03e8c9700f60ae47cb89411cb900f60028f8f04da01547964039800a014c7c7402f80723ddc0178f3f000a3e3c0038f6d00ca3cb4133826b1ea23d7c9128d651f2e397401e8f8903c6478c7d98058807b00bc79f80051f1e0194796826b1ebe3a1c01e406580723ddc0178f3f00de00147c78007008a01947a8827103163d7c7c4846f1d0e3b42032ce03008a00147c780071eda48946b28915026a3e5c72e80599d523e0c3c088ba807300bc79f806f000a3e3c01c8f5100b2016e133818b008a3cb202cc0391ea23e2402c802f1e7e25246b0806f043e001c7b691a7173202840cd803f0bfa16ec2e180291da646d407f4059800a3e3c02282d2807300bc79f89491ac201bc10f80071eda35945cc80ff00623e247dc804309da00a40a485fc806335945cc80ff05c20b2c8d3870705923aa44a4806f043e00147c788990bd63b4c77d814500be00c47af85e906b600a40228f308063359472e80a9000e3db401c84751a261d748ba8f2d02120864005402f800a3e3c0038f6d005e3cb4022825f1ebe11bc7cd80311eee01c405081e3009f17047c44031800e3db40178f2d000a3e3c12d8f5118c63e4c0188e5d0bae234488a804504be3d7c76d8efb0dd6248c7c4917523c604d404f4031800a3e3c12f8f5f04b63d440038f6d10723ed47c4402f800a09547c74005800e3db40028f3f0062374c02d804f1e5a093c7a8802f1da601640ef8065128e028c7d98071025e3e0c7bb8e5d225645cc6424065800a3cfc0278f2d049e3d440188dd3005e3b4c02c81df00b6001c7b6850309e23e0c7bb912b11ba234c85e8f9318fe32142908e5d025e2a6a02cc04f00b23cb2017c0051e7e013c796802f04a23d7a031c5891f2d013e0318f8900ca013c76940658062374c0318f891e023bec28291d900b6001479f876103c23d7c1df80a307322bb41ec825718220cf47a8406380ca018c7694065800e170c7b64063800e3db41c38f3c80b700c46e980071eda12dc02d8f89099a12ec7c18f770df2018c79686d52726168c38e40638062374c0038f6d00b63e2425d8f77099a3e0c37c80051e7e093c7a881351d5a269436880431da1016e25b80311ba6016c796804500c63ddc03886f927ea0282031c0051e7e20447af80311ba6016c7968f011df60e6403291d90522011436a84b7000e3db425c86f31f063a2c0958f97130e08fc449892704ae3d4467d8c631cba3e7c7c9852d0d8e1de48cb405b902201667af800504a23cfa01ec0071f723db2018c03d00623d7c0028f3f000e3db41298f2d0ec23ee201ecfbb00630014377402f9022203408a8f88800b00f40028dd3000e3db40178ed30df601640188f5f04d23cb465a84ff00b5016602c8f5080bb01f47584059800a374c018858e807b00146e9805d1ebe00f408c40578c5207ba01ec02f1da6001c7b680051ba63e0c268806300ba3d7c1348f2d00b200f48ca8cfb1d52397402b80a90a52022c42590bd09121a440fb40639f06374c08e8461232a3d4202ec0071eda00bc76985c700b901660028dd3005e3b4c0e181b71ebe45fc77d4005800e3db40178ed3007a1bec6898ed700de3cb486f82cb00b239740028ea90152018c7c18529021e01b47a892251f2e01fc06182991f260f0425b84f10b323dda03fc5290d9a215c42a892911aa1dec6428f93096e0f02036cea91cba3e0c0038f6d0a520c14149930d027a215413188d51ebe32148ac84cd1f11018e0038f6d007a140c3678f930a5a0a640318f51261a01b442b8f77125215644818f9680c7001c7b68ead0da2018a036c299000e3db4296803d112a4c3425d88571f12223c405803b1f35001602c8e5d000e3db46898ed71e5a01bc86f86fb005e3b4c8ca82f51ea23e5c0028f830a06156c3678f771f26235c25d8f891016018e2e38f9a800b0a4c0038f6d02361e240028f7709e246cc2e18f8903c6098c7af4059808201640038f6d00de00bc76985c31f1214147e580a1005e3b4c0f4804f809e3b7202cc0071eda344c76b8f2d00de00bc769917f1ebe01640ed805b8b863e2202cc90b00b5013e00385c71ed900be01785d3009e374c5198043128a3e242ea81d321f5013e0318f83000e3db46898081006613440278efb00b201b4796876112f20e1c7af80751f3606f423086c90116212c85e84890a4e14a47c980551cb901b613480311ebd013e37d804e80c700bc37d80631ba6) (q (ReplayFast.packedGroup 6 0x242099c013146d04be00981728257004c37e411d80261a7a08cc0130a9d00260098008822b004c511410f8026286a085c013142d040e009888c81f7004c50640e78026282a072c013140d038e00989f681a7004c4f540d180262772061c01313b102be00989d08153004c08140a7802603ea04fc0131385022e00989bc80ff004c4dd407d802626ba03dc0131351018e009899a8073004c39d402f80262652015c013131900a600986ba804b004c01440218e36125a009c0130072268200dc3d92761004e010803905823d0c10f80130036088c10e80250142019401581e303b6120c40283bf13b63aea015c02500720b047a1802b130627f400d8021002602847f986a9092e26d4111806513be089c4fc80d112c6087c10e8faf1f4e3f0412b84871f6e01ec4fd402b807200ac1608063007229ca015c0390582018c01086a9002600ac0ef81e3005e026403d84951e663d2203dc6510e9616ac3df880d104500be01c82c100c600ba015c02b0041018e18d89c48057006c00980a1004b1c6c01c821f043a444a010c03905823d0c068821f043a01fc010896312ae01f41ec80af0056260c38d881112da259430b808a804301fc01c82c11e86271401080631302004c012821d13be089c0b481591d79008601c82c100fe260c4e2821f043a0c6c057871b00f600844c78a110112370a03dc039044629fc01583d907a625f2010c21d043e00e4057912d0582271400980211022022c33681110b561eb406c807a811700e410f821d21c901fe01c82c1138a03444ba821d043e00e403f80af0116027c3d6807a813f00e404581408137194499d408b8026087410f803900fe02bc38d86a9092e0b0401080d90ca21d2c2d5927880ff00e41608983138a0c6c01c82c11e86087c111821d13fa01944ef82270116095c12c825b0f0a01fc6f1408b843e08746eb826f04e61e147d4807f90221c6c7f98df080fb00e47a189630636256203dc039043a0a52031c03913aa26040098025004210cc6aa816b01b2018c7e9407181be38d2032c3eb14fd00e64ce807100ca00e4354821f00260874951812f092e1c6c4f0407180721aa400984988073267403285a300724fe401c8065133a168c1a183410676004c01080d900e227ec03193c880e332040384075844e3b7a038c971144a27144f3805987a64ec201cc039133a01642d1829680b3267402c834100c901664ce8059025e087c10e80650f5e2782032c297007101664ce86b70d52019409480590eae29243ba833b0f4a087c10e8d07202e3ca468480750a5201c44dc4075843e087478e8f3504aa3da2038c21f043a273416a8f171e763cd411486e501c5019602c86b7043e087452489e080b703046968c8280b319448834039933a087c10e807b007204bc15982b700b201d44068824807301ec01c82b500ca1ac4354821f043a016c38e807112cd01d62f78ff51f7a094c7074071934e267201cc07b043a0884163843100722674032821f043a01c403a8f2e80e31ac43548013004a1c7404c807080f701944ce86b70d621aa40098025007204d4094812f00b61c7404c84f109fa476c8838757190201c60b589c11da9016e02d807080eb3e4412a8f4080e30874797406f84a24022036d03d1fea09547de406580ca4a8c4ce812f00710196010899d0682004c06c8e5f133a0d0419d8065136203044e6405b80b61dfa032c99d043e08747a08f2f05a209547cc87a91f21018e4da80c113f5016e12a8f9080b326446be8fab04c23f7a029c6252205013e05c8e5e807b17943254039843e08744b340338cbe16a43414031889e4d7a017c0d108460f141f283eb12c2257c21c941e8057087c10e8ddb0f0a3bd200bd1a7076d003e21782da801719444154007876a0ecc20d400580be02a40054001800e3db40028f8f000212dc25e84cf09ae134c7bb8f831ba63e240078f5100623f14069400f800a3e3c0038f6d0002135c6e984bd1eee01c42698f89096e016a000c02b000a3e3c00380011f26005c7cb800f1ba600cc3c187811ea23e0c28084ea801f00bc79f80051f1e344c139827504da3d447af800f1e5900ce0008f93005e3cfc01580051f1e001c7b6806f00663cb4133826b1ea23d7c27584ef0a02078c7bb8f831216397464288bb11a23aa488a82e3237a32840338efa806700047c9802f1e7e01bc01580171f2e00147c78d1318c6015436d8045274a3d4472e82391d5e0aec15582710e0e3d7c7bb90030756039c67682f11d5100be0028f8f04c2095412d8dd31e5a318c7a84017800a3e3c00b8f51005e3cfc13082551ba6318c796402f802e3d440028f8f1a2600bc007922509563cb200bc0051f1e344c139825b04ce09c46e98f3f1e5a3d7c02282bb049500060028f8f000e3db400b8f5104e6096c13382710f1e374c79f8f2d1ebe000472e889511ae3aa417a8f96800311bc7cd802b000e3db468982b904963e5c0008f7709de013a000c02b000e3db40008f830a02013a000c0051f1e1b9400380011ed9005e01580071eda00147c780171e7e098412a825f1ba63cb47af84eb008a11bc0f184ef0a0224247cd8f771f063aa43c688bb1cba0abc8a785c706fe3b4a00bc02b000e3db40028f8f0d8600bc00b80391e5a09b46e984eb00de48940f1890b0a023e5c72e8f830eee038a00bc02b005e) (ReplayFast.packedGroup 6 0xeae2bf83aa89070fb492c447b866231c223cc7cf282511de05d80b9174111d62c38c5c88df10e461441dd887a2d8a054c1dd092d00160548004803b02a400e4461815220d20d5d1e10355100638f9265219109662168258878702ec2bc83b78c2a38a21dac08526d10ece43d8865010a428a1d5c0df0242217c430909511d248ac69843a58c260ad21d1c43b17b50e7e1a883a28733161c2be8c5e87270cfc808411b879e33ba086c117137e043408d938886fb0c4418e8b6e86ef4a3c12280790f25062e327818a85bf1cb402d42d19906058c1a8822707924ac20eec0110b7906be32f8449085e0b7c0ee92948297052c0d742c9862e10ec87941af80f206ba067c74d0cca07c48538651254614542ca93ad22021b7406780c30012125c25491c88577413c3a6910b0fb2030c00487130f690ae638d8942855b15ec10e4299a0fe2bc214bc33104df0fa48974259867e4dd211fc0b527e507ee2dc8028815302a451e8377015228f412c866503f62814211829904de26646a081950c464c5c4eb8977087609246a4831508ba349c51389c7118a054c0b185950e9e219c4f481ff0fae0fac05a8d3703d610142a580090c72180471340a983f628142118259053208fc1378999052e35040ca8623262e275c4bb83170876358c22e8d27144e232c0a98163118227a415a815107d618440f58a19012e02a214bc1fb140a0ab4164832908460a6411f847b08f220cc1fe90f084b30a5c4d641fb83f60a5c3a189ac83f70b4414b8299047e26b44cc815b057623e447a887f121e1f940fd867712ee02ec2c38259144d0a5e11f8299052e345c15c4297853211dc7bc8297094e0df2168c2d1047d0df611f861114310de621a85ed09224e6c36e8824852f0a5c164c2c9047d0a5e11f82990cae19cc487886711ea243447d869d08f61a5c23b8a2f052e4df43f3893f12764c7434e847508f61a3c3e985c885c31c4403142ad847e195451742478892091a14cc37d085e0e6443d887910ce23b447b890f055a0a6451386511ae2209c4f487cf05c10a6611f847508f215ec297829907261cbc4bb82d124da271a156c37d073221e447b82ad047e1a7423a847b0d1e28f4418837712aa24ec1bc89e90fa60e1416885c886f308fc1bc82e10c220b443e7941314310e661be823f08ea11e498e89e919020fa46b887dd0e5a19445138c83138e1d344578741147a15ec29788eb11d223dc48783930c0a181c40b836b145d0e4e11f86710576195c0ad89ad0e8626621bec2ad14090d761ae8aa2855b08fc416842308f611e4137837d147a26641c289e906f24c740b186690c2221d443c8a19117a22cc47b871b08020b8450087cf13ea413c1e382ac870b188c3eb8c810fba0fac031837f8fea205a16dc7dd05b50df611f882d06ee28f21bcd31d02c621e447b82ba86ef08fc23d8a2f0c0e0df44e38377144e19443a58d7106f2208a1bec47b209e1cdc1bcc7cf197627a21bbc47508f20304641887b10f223b447b853505761cb40b18c8113d10dae3fa87f1005109be11f861304dd0d9e33280f70b2e4662069c1f10a2a23cc2ca92a30ca21d2c6aa864b0a8e101c2dc85bb009a030c069432f816a4a8a17ac7f907b50b9e20587e885c71d4c415424988760922170c47508f6058c2e742dd894e14542c88eb285b70fac40b42d58cc601ec10b42d389624f92168c61313310b263038a2e85834db4283848b01850aee23a847b0b9502a605483a8857311ec23c865710650ad6416893485671f8c1f680ef8c520bda074c0ef01d2009214bc47b08ee0a5a157c91110e60742156c36d044e271a125c80f104d08661ef8218848f0d0c85f423f946a491c51782ad0cb2092c11f824702fe2662123c247055a092c32c823f030a4a6c4fa423f848e11d423d84770bbe23f447a823f0b91092e125860914310ab64d682ad048e11241578d930fca4a44513897713d202ec14c920306dd0abe92382df048d0ab62b98fac848f091c50242ab867a424a14cc47508f202ec2984297830a334487585de851f1eec12bc7d500fd091e123828f0c0a095c313826f1311095e6f28256851f19f4147425784ae0a3e1238a2684af095c33e8605052d095e12b86270cfa0a3a12bc247144232bc1258a15053218544c94247848e092c50c8a3d04ae25dc156826f05550ab61258a190c2a0aae929899884af15e412b42a78926124400693e0853309bc4c94247853214841478605054e091c30d8a2e848f196412390eb27d10a9e290828f0c4e266214cc9ad0cbe193c34086050c4e0a5e1378998852b108c1ea8293a382322a147ca270496193c50c857704ae0e4c4bb4273865a358a138d34f0bbd09be23a847b04cf056c80c883a84cb0d546c242638a3a141c287804700f50966a038a3c84af11d423c901d1aa5092e327805284930c546b14139813204e2123c47b08ee05fc2ef423f8f9e38820e8c08307ae074211bc42b224d08a64a8886c8447029c10b422190d24b7210fc0bb1a62037c18c8d34843b0c5c416910484330d54737420d91fe27ba0fbc283066a32a20f1cc8b1c660e920f0c593129d01de03b894283bf14f49cd41d38e9a1eea0e4c3e902d9071663c8bf8837f103c856418b8c4e38020b9c0690aba44aa009c16302b62b7a007c013001d05a60098d6c8283004c69140918026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe348df90fa8d1701e4301467d8c3e0e52321d15d21f517ee26d8c808a374e042fd44b789221b74501449f88722d121afc15b161d0456328811485d70c5432142e38e922ba201dd31d17e500c61418030803f00ec1718d15000f198408b9049086a22bc82786390faa030c00487f50e2212bc71387091f7e180c311807905d6007c00381a885c7069401d409d8c3e02720d2ccb10cc24124457904f0c721f5400480c30fea1c4425787090c0601e40d28244858305b40168ed483b32d4461f8bc9034f15f4244418f986e2c045f986170bb102762ca8661094e1c6c16082dc8123199c33e403b8076027431181a7096e02442b5817185c63512048c8af086a34542538c950c4619849b68175031e06641af93eb093e15cc0b8809106d63ad43b781d8896f02740d384a70c460654716856b05c718e409541a78cce17b40d341718cc2129c9b691572312327c31c86471d6a43fc17180e502e1127e33a849f121e4d2452c449f8cae19d450f890d19ee2a1a247c611154100ee04e862300751146228848f097a39aa247cf7509ae3722228cf631ed2132c6e3403b8bda00ea178c1f324a105ce023805103cd05c6228935e80cf19442b1403b813a0e5425393fb072a129c04e82910ba605cc6a28ca30b7612dc7c58f791dfa019c24f88dd00763e7440181ed03d2025c0b8403b8076170476a8f6f00a205c20b9c395094e19849b6809d031e06541af8d1502e61fd421a88af09b60dac45581d988a21f7a048c18f094e19849b6851b0a3a0dac2b7809109f2123c2864173813a0e540ca84a70332063c330936d22ae05cc2be858718cd05ce7bc80010de218e468a835f02ea12dc0b9828303b24e04095935f0e2a0bc49e341d981ca1dc438c918d10363e447a081d904c237520b9c245069a3d047a98a57143e4eac06f817285c710d43ed82e2872b199c0d3c5b315323e120c3c16317f902760c3802d02da027430f85d71d91061e04e861f030d00ee44585c700763dbc8d08f2e830f02740c382dd07521a5c96c84a70cc21fe49b6919f22ae069c31c8755214e1a2c3ed80e4830f1a5c1ca809d094e12dc0b685d30ff2467c00091570c72061c34a8ec4830f3e2c3478f850b8610d4414812b1ede1c548d0818710363cbc6ea83ad12e51a56378869509391a5e21a809d094e19849b6816d1f163b5434e87f509b6209440186971ec11a768ab863902561c541f7881a8d2f163c0e38b008d1f15f42c386131619027634785ed0c0a199c54c809c8d1f17b4347469188460b22347c16d0cce2a642d98f7b1d8e1844009468ba2724d7233ec5b315323dea30cc657270d180618a832d15b117d62c3857d187917be1af86ad231909961ef82648bd3129c64a45d78c2629522eac6391dc1173e24c850c8b93412c64c8e13208101ee0d1807b131602ca2ccc6f91031163e2ae858b95ea0f1c57445898b0615f4628456f8e2a1c64014456b895e1fd42ff4223889e088a2aec3cf07aa2fa22a8c6110ced153e3f884da8a8f1d041b5453d8b064e8a29ad38127c914c61938888807f066c01f44f7987e199c27b8c368a57107c49544f9833213e2282c5871805140e3a68de886b70d6c9af42118c22316a04ecf8526c23e2a035c09d1e0601ac10844ff87ce4a043ee8c81249a0ac49ea44f78b6613da27dc57521d913e60c7802489ef184481944c78c463462260d04f2092200c94944bb810643ba1ccc399209e012c19f874d085e1cdc23684111951122632b88471e950e66025921f155617b424493ef16c60e6425d84c6873317b4333839918c2087c5ed448980962aac33385ed07321d0c2609377060a122458984f5810633f43be44c180961d0c55585ed09122c4c614815b0c26020c3be83d1197d122605d8c6088eb010c672439988ea0e646344405a2f249e21d9c80b0573030c3da404b80964ab415c42d787aa056439a42b98572364c02542b998da012c6228aab0c9e014c15c865d253a2c4a15ccc61065a315c05d83b31aa507de00c84b4822f10d43a681f7209d012e635811700963554206841d0ca21d2c41185ed155616542029279016a3684026914501c6199416b876d0ad60ae43da42d789122d8c5ed82d7278512265a58bc303fe0b5e8c08f4a81c7145488080e280972aac08b804b08ee035c6228c61175615f46a983211ca621ec2cd88650912048a025cc45022e2aac26090490c7a1d3421a8aab09ea0b5c19a8de90eda012c3db85f5226a3ac417e44f598c22d8c5ed84f18afa02ec80944c1a09e1f3c65884c1074631842be80bb1aa61cdc43d8c0910ca0a547488121162609e461444ef8c22121c33890b70a6d13b623b8e5e89931f5406144a58992311208bcc6b1556045c2528c45099231b42c38bab09da4fbc96544ed89922eac10a83a3248213ae92b88c4829b053490644e98f8e09ce0a685bc822f2aac08b8c45065a31b208bcaab03f209cc5558c450992045c0ee84e7a7de4f8a272c3df1de109ce10a827303f22aaa139c5ed188a2aac264827317b2092462f427398c20e8c264827289b71d4c3a0802889a7184c58944c9905a31b208bc587022e2d82263cbd918be128c5b044ab8e0a1ff2252c4ab09491306622831517b512ee188832b17b112ae1908325188512965c8832d1751128e2be8f8c822f26fc08b449591fe354a244c08718ad) (ReplayFast.packedGroup 6 0x2c3c21083cf09d6116235bc6b7187e001c6258bc90e8e2e5a35bc0070a9e4ffc35b882d162e2ec46338c2d0d870f3c50446b7800e153c67445b38b662f1c1928b6a8b670c641858b948a3f4f6c5e4428d8a3e0a322a7c32d19260c845b9448f9d424bba1d7d13b026503463ea87db01a1001e00f921f000d0afe00182bf08310936862824d27c9041e52a8a61282a2a32003c007003e0cfc91a8007003e02466c88411067e10b49a84007803e10b408383e10daa001c1f686230bda13fc04883af0e2a04ac23186390ffe455a1d7c81d1a1a153c3724091891e0242130cf191b2d09762218a7a820f007c2168107000e17b400f842d246209841d7866701462a642d9825c84c3001c2f6801f085a48c413083af8c3e1ada130c6670146406c0488a990b66372c4088f3704c23df21d6cb99075e0eb42ff45c38b863c82360c04709311ade53d85d7151a08f479c424da18a0932358c4a70dce129c3308d4f04b647b43664697955e15ec554468b9e8e372a2f7c4f90d51170e80085c28b9f43dc5de45c39fce095481044df8c72209a16ac0110bdd0afe3968cac84db338c15f407b841e067c16a851d00f5096e25391da8223301405d877d15d1001e00f921f003e001c30f88af0222029419f825b26b2199c00f80070c46096c5cc861f0bda0444052833f153216cc0518379115e172413680a302da004c7768ee504ea36b212dc0070c3e17b400f86670c4610b408880a5067e2a642d980a304b6202c41282b10da109b664087dd0e820dac40a425b800e187c311811101463432088c0070c46187c333801f014617b421683e307d2092c40781c90bf2204431c8637209e20942d98a9904da04445cc868b0489044654c86670b66028c08882bd04b6020c0438b0300264422136c2b11efa372c1368f20820f48c436a4007803e041c052801f085a17e41f688af0bda041c9ba800709be170c2539157194618e49a385ce845308a47d78fe904aa409a323caf526e62ba22fcc7f10c8d153e04b8efe8a1b01bc40e44df803e10b4083894c88c720942a78816855318e431b8e26820f17b4154801f067e10b43338661020e16cc253936d08c61b0c00f82a90cce0cfc2f681070b66118c25388af085a1adc40d881d025e1fe43ee86391afe35142e784df012e22c437244df83de137c28645cf9d3e45742e744638cc2129c9b6842d07c60fa423186470d8217e2323c7f510061b822fcc3ed08c60fa41f186610bda0cfc216881322ae1ac431c86470fbe207c94b41078cc217b4154801f067e10b4374923108d635fc20886c909fe1a5c2fc8715094e04ac9b691db09b6041c89a88b1058d1a5e2f6881d0d2e129c03746c98dd617e438a86c902551bae00f842d246235fc2f686b7103604bc364869795321a5a374c6610bda007c19f842d07da170c25386c926da4a5c413806f0e8215ba037c50700de143a2e1c3ed0b8517e632285f88da33c843688e0904a63fc2368c2691bd919163fa85450e3917e640b85f90da2191438e84af0dea3aca360c7190e2a455c32386c08dcb1ca4372825f1b191b9679282511e7501be023913680db01b4037825f04d63eaa370c4db10491b0e38a812b09b618e441287ff0bf101be0378fde8553007c224842d055211aa35bc8af103647f43fa836b09b604ac1438ea68553007c224866303e210b41f183e90426067c37088af0d6e455c22481f1085a18e436182a9252d1b8600f833f18a6170e33385ed03920de42d98a9901223d942e18ec68dbb06f46d146db8d4a1ab438e425d9eb2372c12e8f368dab4314947925b048a4aac6c146cf8cae22047a5425b9bfa37bc12d8e248d9b1c9c3b945f9902e206c36885f88d9318e42538d4522ae476c3fc8d588d8f0dac40d45f98cc2206c2fc9157095e1c72362c2c50db60afa361c7cb08351b062dc87cb0fbe00a235dc5870afa2f5235bc36b0f2a1f7a358c7cb0bf217f425890ce8d5318846a2401f803e001e824863d0e6e0694003451b8c222a9a27bc35102b24d8a157c15d0c260abc33844f1980a2ce42788bb4896f185c51643718f9e0dc2034c4a70c3e35aa00fc01f00d2087e54b8171905a2aba034c5ed043e0d840b885f50cc2199c3eb87dd190235c488585fb0e8218e41b584af0bf2187c25b85b300023e047b88f650d0e1f0436487010dea1f4c79b8f7d127201a425e8e30843f13dc0b888af258217d43308c4b187e4ee401d8b510abe087c43a886716022f2484a890f0c4619c49eb84a726da32540728c190882082c10480dd02ea146a27bc1710bea199c5f9816309ee188c30f816d0b663b1a27bc6a9032a15ac09586391a8a0de427b46a997e6058c0b68dbf160105c600f882d02e219843eb8c670afa02ec6a98c811ae217ec43d88670e5a18e425788ed121e14cc713862f0c0a19c20b8c01f105a1aa46078b6718ce4c7432b857d017621d4433855f212a243c58b90870ce2188c0ba86110ad605c462d46a9803e20b410a8c0f18ce2f8420f931d0afa02ec18a843b10f6219c43288c50242116406e83c7115a30b22a3c57d187d0e561f587dd1902442c2a38816803f007c39b83948d3f184c57f469d8eb24c22347c7dd0d1d1a5e7be8f5904be3cda33ec507008e143a1cac01f0fae450c6b885fb0cfa0e5431c87f522ad1a561aa87f908960f7c01f908d0d1f)) (q (ReplayFast.packedGroup 6 0x16249de42d5801a0b5215dc59b057516ce41689688a9f0c8448e41a58a420692281c5b30212153a1d7d171075d0eb61d68d7e89ef109c27b44458c0e231a11bc445046d07261f681c880671934019449f887a127a20cc4350a05045e39b81168733001c1cc435d8fe60d7202ecc7700b909b68588283088e0cc420c842d04d91b6621e8c728d7b183c8e1467d885235da08ec4310239196632c90b28cd71bb43ad4455834a063c22a882d18cd11560d2801d08aa1276628858118cd115600e85730c3e1b440c781a5161e115438986c317ae0c5c1af901488ab06940c780f7000e0d2c7a9854f14d1069600e857b0aea063c2b981a518b62f442978b0917fa0f5421d830f08a906960d2801d0cda15ec2ba85730ba6129c30f866b0e3619f428384990d7a1272335c18f0db200742b986e30c3e129c0d2866b0af62c5c5b3801f0da2303c06e8d0b19151b66379801c8d2315cc30f82630ddd06960c781a5003a1b6438e86e30aea15cc2978b0916b2184c5fe86570d21069636c801d031e1c9c0d2857517a238545cf47278db2007438ec57b0aea316a36cc01d031e15cc379871d00df187c253871b0a0e19f424c86d900de35ac41187bf1212096a38ec57b0ae62c5c389c61f0da203743718b670c264c02379c61f0ae6098c2be85730ddf1b4407b86968dc710ec21e8b308dc310ec53d46cd8e5a347a361c43b17ad1ade21189f08d230f5420f89f0893b3dcc9ce8f8722321272131c61f094e1c6c6b582630a0e19f448486c10db24d2a0c7cc3f003a15d40c78c368a5f1f5c6408d710e8a018c31d80c31be5138606e86cc831f00742b9818f094e187c38d850d055201bc40987f907dd04be06e817504b604ba131c663094e187c38d856904c64bba166c433005e209a154c7dd0fae320440987f500c5063e61f801d0af6312a00fcc811ae20aa48a38686803b063c00f801d1662138456d418f9792007e00f801d031e20b4166852f0c260b3432b86f28a5f20b4297843b0c6618143088b090e36129c2cd850d00de0f1482786ee8c67195c367867114aa2434487909510ce082c06e85a30d9a4c74574452f962e138632b9076859b2d7c55e8b670c261bac338862d04ce12142438b590c3e1c6c2538dde8503219c41d42778e364daa0c7cb01031e110c33086130cae28b4831817502fa2fcc60c84330fba35c41aa83df0ff218e431e83bd102a4f548df91a500ba180a11dc6130ce104be33084a700d247b4097860283b3320c5cb418f803a2d420bbc329199d007e0bb818f087a195c00f8675121a243c48c909510ce2334104808915b5063e00f801d166105de00f8bc88113108c84481b925e9007e044801f0c2619dc48c88cd0e25022600e92c10cea244c42188e71136243c47a88e9121a425400f8b5103b22a5c221861921ee082406e8c190ff205d465180890b461b340c740898ff205d46518c370c2e30fc6258089172e1cbc35b8759239a126c24384e10a5e06dc3194089986e063c21a83df0fba0d548d2838b04760894189870d011209da00fc01d16022af432b867512322334378848902ee007c7118a42803f388c00f41778cae1a4205fc6570cea243c433890d212a1df43a480bf07e218641048177000901a62ce8d4e803b007403482cd105a2b6c5eb8be1034a2dd4309828115b603dc2d186cd0182056c0b68e291dd6187c5e842cd803a01a41668281850229ea166c0f7115a4ffc56d8bbd03030f3c3b14069803a10ec0c082cd25b2001c0348a8d14e24ed455486c314a90b36416843b01ee22b437086e30b461b342c786ef059a115621191c105c50b360b6843b08aa0c245c5870f17060b8c0ad863106a221d474e82cd11711bbe21d8b0f1e9a2b32371c43b185a2ec46338b17079e3d32370c0f7086a06946338b170c2620ec0ad86f510f218b447b85cb0b9a121c3e78c5b104e1ac62ce825a85034b640344181a5b206040348007003a29c437888cb1182175c33b4181803a060407b88ad050210ec3b183cf17163854612428181ee22b40d2843b0ec60f3c616831702b640520c0c18102f109fe1848aca830303dc0d2842308762c5c18b845d1196230433b86050c221b8458441798dde2c3a00ecbc90e4e007407b88ad0302168c3668b01187e1c6443a8b9702f20304318855e830330fc38e8b9682f330645cb8bf3087e09f4214921c803b007c07b88ad034a30fc60c843f1602184c3948bf30796418c645835102b2109c9a9862d0c6221d443c88b911ee09fc14088d91ca2172c0c081790fa2121c00e8c370dc616743584729915e007c64087d71ae2136c25791db1f7e16740ef89c90b7e312c61b8487047a1c347fc4727a5b201a454b471d8e8e312a0e6c15b07a2073238ccc8319162dda389c30f199d1c3e05b86f28deb41dc37a46fd921e219c21182e399160b8a37acb1706821d3439b86e715d2146c58446f38dd619c2378c43b06124902377ce1515991bae47f883a8d231a4458b46e98182157a35bc72f0d6d1b9e2d78e1a8dc31674368c6b10fea327a366cc810fae35c43a280c323d11b262ce8eb48d6f0c343ce44eb90c2219447489130a6618bc338406989d6001c28f84eb0d6e1b2461f8b01017a01a492b886080d3048c1da808100d230da364c007172d13ae00393d927fe13ac06b80bb068a392a275cba7184a) (q (ReplayFast.packedGroup 6 0x15ec11d41c18d3e19c42ba8c3502d3198430f8727094e4db4072411d8666195c486890f212a219c87b803b01e2306205fc0dd04810106345801d017e01040b4811d0dd607043178b2916ce1d7c060872f0af648120e0caf116cd04769d488ff023905a600e80bf02d2036619d865301f2168c06c4169803a1a2c05f80411b4e022648788670ebd010632b804102d2022409e8672811324344878919212a219c466808882d3195c09f8af1189504fe487886703b1046e3b68548817f1a2c00e813f017e046c08e848f093e06045a2411d969e4b04578411b8dd602fc3458b5081e30f7c08e40bf827e1a2c00e8657017e2bc433986750ae603c4625843d0cae108c08d8c2c81e3185c30287f901e204f6211813d19364bd443a81c119ed03c661a80f9193d02fe486890f1232425443388cd017e02260449086817f195c486909521ee042416580f1182e27b42bd80be81e3243c43383330482322c0788bf302d2427a09fc117003904f684484231936071c97a40d9a4ea04f409f851d01b11d3e020801c8143320c41d8b9680830cec07c876d0b4604fc09e8727257e0104050470f8e1e2e5a131c44b04c51c9e07c80688e274c3c00e46918cae1e62345d221003918ce1138ee28c070cdc9bb80f90eda173e2d1928a8b9b03e43b6928a89eb243484a90f7185912de486890f212a219c87b8772891f03e412043e381f21db403443b79916320c5c1435f921a243c84a886721ee322c5f4426d816a09b206cc04101b1098e14192b2803f15ec2be8a78803b007c5eb801f003a0d7c56d8be10af6184c1db8613025a03045ba833d10a6098c598435f803a007c3c68adb176a184c1af83b7825e29ea1afc6130686091c9bb8b31177a195c8324301990615d47e842638cae19c4831890d176a425484985ce825f15f405d812d82b6157c3be862f0c5a21ec43c88ed11ee14cc1f185cc803f007c003801d025e2aa45878ba7025a319c2c38262825b007c003812f174e2c3c554801d025a098e309827d06164b0c33e887910ce1cb447b890f282e19c43e7862d06be1732097c01f025e098c1db83010e8e2c5a180c263003a007c09780070eba0edc393827d0e8e320c214867d0ec221e4836872d02b623dc3168301282d0ede00387270eba2b3439484f484c7007c09780070e2504be00f801d04c604bc05e830b0afa09f4641842910f62194451829b0f1a329c1138ae884c7007400f812f085e001c06080d70f1a2a14016816d108a1e3a097c00714e22b342be8729025e0c4496d412f90c2219c3be412d803a098c376401f825a0074587812f003e2d7c96c88531d2a30943e58ba6803f184c2178443003e28b40be92311849007e32b86130ae6127430f84a7003e0bd69198c0520ca3092097c12d025e00741238b5f0cae2c3c037878d0f2a4194602412f961e185c0378c50825b0edc084801d025e123c17a812d096e3a543a744b79ae218dc31c83e90fae1f74217833d0bf640443fa840f102a1a3c37c860285eb2c5c55e874710a62b32096c2f50c2604b2247c57b0e3a1a445b3412d885e123c224866310a604b47f089ff217e091409488450d15123e59c8b4502b6322c213906307960d4443c862d11b2355c47b85cb02ea1f3c243882716b218e46b742f5a5b24ddc5b3833d0e8e2ca2097c01d076e12dc17a86570406123c09787790ce1123e3eb86050ec21dfc3a387f50bf602da17ac5730e3a187c253801e825f110c2178a2d02ea05f417a8d710c6e18e43eb8443091e04ba25bc3b7003a110c32b84b7162e2ba42bd851b263a2c2443a859d0c3e425442786d0896f110c21792310c26195c25b857b181e419461644b78cae28b4831817d17d10ede00e824700de1e4c25b8abd16b22ca42ba80c1076d12de3bd8443096e18cc2ba8b08896f110c1a193770f261e342178657025e43dc0be8883096e219c6458bfc87c71cb41f147d18b461f42097c65717161dcc43a86e9212a15cc2ba820b041204bc60f47d3844e09f418380c105351f4606187ba8f97415460247c79906030415042f78c3e0bda3e0c0b90f1d1e66309906485e70bcc961479582b61e341a1937717ca306c97c887910e60f5c802479386861dde2d181d2896f15d425b448f8eee17ea131c61f05ee098c24740d58c2e03541da41d3a09e22bc26481d28f1f089c71c478d8fba1f5c64083e9246a018c3d787f51029123e253861f0b3635ac74f848e8f1715d428d40b18162420c67343e38f9e505a131c59b04c50bde3fc83e305ed1e262cd8e528f0b05d43c1c59d25dd0aae5ba82ab176917662ec8abc8f03103c900477f8fba0fa440b4735800e035c39a47698ebe1cdc59c47658eca1da4457904f0faa00a23bdc6130c222c223bcc661121e219c4869095157a195c2218c83263a08245668ae902ea1f5c6b885fb0c721dde25787f50c0508c601584db058a0b0c143898b046200a22ecc5d916711dce6418b8a8edf121c584406f8b3601ba3b0c613162d1d7e6418b288ebb15f434b475381ba438a3a7cb290e771d1c5b347358e52397a399c0bb26811ca605d80c114e11c9e185831917611c4e5388747155d1bce5de941516611bbe2bd857d14a504b6236812d13fd11565ae858116a506960dc8886831f0f3c46c401d831e069422a86c3003a15cc2978b0f17ae301418782948ddb) (ReplayFast.packedGroup 6 0x7c49af828508621f7c08543c387e20f0c32a860f0ce6243c43384e50d160ccc486909527d2176439885250af6180a2eccc8b167114961f886550c1e19cc487886709ca243484a93e9123223342ec817719621492345cc8b1509180e3b685259916303a272cc8b17690f0e55583c317b6077407a824087e310ec1e186550c1e1bf433943c393963022013c3d9004d0db620a840b07190d7e8448153043109b620f831b044e4c2c09fc3ff06d9041e09f8107002a012c96b860f152e15f4338890f10ce4ee43be42198fba0862083c13f020d073e0c1817f1689041e00a8107039e1ca42be826d0caa157a136c57d07862eaa0e7c1070afa0e6432a860f0ce2244c43281cf04da0a5c05d808302460cac1888be084db244c432890f10ce15f404180bb13de048c1958c0e839f041c1cc860f0afa1954338891110e6243c433833f04da112412c8393014a0f1404181cf030627bc5f4426d867e041c1cc860f0caa15f412c923504da1762083c0151556361c32a860f121a243c43388f5190629c40838697025a16dc0ad8749063f172c1fb8524820f361c487886719162a14307833f020e11241c94107a126041a155c15d0d79073618f829e82170f7c3ee822f237e01f4085908c827f04fc155860f0fca361c488887324d630640c181cd18310aae09f801509c904fe09f801527de180c3078673055624344878b510d1642544338c8d282a076406e824118310aae9f782ab035a09b45a281831df909b63078673121e219c6f0801d096e0d7c1f886f304da07fa155d3ef0c1e19cc487886705562d9c3af857b067a424c2ec42ab8c1e19cc4878867121a425400e8c8d01ba1a5414c8c8b05560cdc120909317051a565f083371916424c6074603a7de31b46228b6315e20a64486890f17564254433833d21ee322c614909318110abe07a92b51b8104fe00a82af0c06045c622813f1b0d0abe00a8667055e091c6228d870c1e243c43381d906821cdc3a686e702da18ac77742af8d16191c1578d870c1e243c3798867003a322c3b442af8c260aba345cb5117920074622464786864dda2fcc81b077a0eec3888d2889cb1f9462242af985250545b1401d8886378200ac015003a2c3a0d2c7d51025063e2c08676803b005400e82af08462aa430983d90975007600a801d034a0abc4168c670846045c5d38613107621d484a84e516be113c07a88ad22de30940ba818e89cb195c21e90f7210e30940ba87f909ca301418d8294834b00740d280f5115a0abc00a8c25079e10e43b141a5855e00545af813d8846195c21e813d0ce627c40d282a4855f00541578c3e8b9f160461742af802a0abc587452f8b0e4b2a157c01d042a14bc389801d088e00545548b5f18ce161c32b9281055e3012297c01d088e005419b8b5f20224ddc60286911849144e18f8e6c89eb196c33b429d844e0a721f1cb17105a2c021e1cc8310f62194653412d8bae04b21c8c3cb20a5008e397832300450b561919276847702ec2af41a38cc604142578570802b007410a8014833f1ca405b812c81b300bc1c8407ba2de067c0d1802b115a07c49af82d500f501061e789a28047108493b83fb0f8d005600a804115790056020801d002a008c0038a55159a036458b882d064a2c0422392810393398c57440d98082008c52a8007159a02f42be865701b22c0421e832100de035c584876f1412146c72783c527762ba206cc041004629540038acd017a15f432b801d067212849bb8ae915ea0c7411384411ff603743b6928b05fa166c97580a31612021c6ec4023802a195c020801d00462c5c416857b1602111c19b842f26ee40442348af515d20f142208351084e4c740b1851b0c8e21d443c8b090f9e4254459861f104e08241b686390c6e05d411385fd0bf22b32011c657003a045c56681c91906219c487867100de1dea00ac6570082036411d8023000e1bbc33a8919119a2c0452a80151599008e11d80d90cae010400e8b01162e15ec5789389123203744668a13159a09040118af485530ca4882423b81b2195c02086670d16001c3778675121e244c58b8a55159a23a443288430a250366020871301b2001c11d85750afa01bc526423b8cae19d448788671906290c0868ac281b31c4c32b8041003a2c0421e81c90cea2464466811701b22b320e4c57507c62c220d8c31d053d01060d88041000e035c53080bb0c260f0c72a861f16b107065cb882d176106c602081c90382195c11d857d017a001c06b8e5301060c746cd81b11f6614043098e548363370c0d88e4a847715f4003870e839307042be86570082001c00e84470e2648cc94081c904761cbc154423b8afa195c27a823a855302f42be8ca70c2613aa0e4c2af170507060e080410392087c003801d01ae1ca42e787dd08661a5415485730a5d0aa621987dd0cae394c23e82a90c0a12dc33845cf805a14760b68e36839301040038a71003a111c21780d708d64a040e4802d2051144e05e872f064a14cc090879d0a261a720e3c44b224d07060208734823b1db419d80f90b9d036618d924080831a2c020811d01b205a65a8882d16cd036600e80410d16047408b80d916521ba42ba806f16b1047600e874f023a05a421e882d00362ec20b4c657172e312c2bd86e8823b195c457811d105a1bd40b4871c823b22bc32b811d0382)))) (q (q (ReplayFast.packedGroup 6 0x15cc24e87e31ae232041f487dd0bbe18e431b881509361f348b4856e83a702d414f412d8b0e2972013c02700360054630860f0846074c6028737039e04b461241d387aa322c43c88f703a62e9c113831b26a60fe414a41d3a09e1f3c9b34027804e006c0ee81d3004e006c61f82470c1e006c6028aa9084e0f5c25d41dd9d2a30fa0e9c01b025f00546304027804e006c61f80d599021f74219873707d21e04940402780362d7c00d80270c1e00549f782f5187d009e00a93ef003630e45ad861302b648cc6108fa10456220c5ff88670e6e26dc5d0401b802a009c06a801b08a61294307865508a620b40e98169025e303c6b88c8120ee15cc3ae85b7107603dc43a91e923b623ec24d8271075d04be229882d03a605a430786551916418c43c875d10e603dc09781750306083c2268c2c83a74fa4140888281430f5420f845881130c2414a401b8036009c06a80150112195430781dd0ae615f40e98215047635c43ee8c810e5a1d1422980a110ea23ec15580f714e2016c53d42ab8c7247a48ed80c309361f343f185b70bb908ee1ec83b70476219c07b88c514e2067c53d423b876e21e44338873118a088409781750306083c21b844d052a2e2c1848bbc84432e0c0cf8bb483a707742b98015004e035400d80890c1e074c82741dd802a009c06a801b0112183c32a8671121e219c0ee8015004e035400d80890c1e1954416904f0dea1cdc3e782aa8113114c02580890ae6046c5ed83a302222eac18483d914110226229804b01122eac6418867118a046c5ed83d9033d046e19d80f50b461db487c854927cd0226229804b105a413c37a87370f9e18b43348cbb1811006e00a80d5011215d42be8221003608ec9f48b2916b2298418f811b16610c7e21d805b06121cb414a8c81167108ee441886703bb114c050401b83ba006c5d54221804e02243368573209e1a540e9c7370f9e0aac088c34103a5022600a93ef01aa0444110860f0cb202243384221a7de1ba45d54111802a4fbc01380d5105a114c82786f50f9e012c30787370221067e210843b1f2904be1ea9052825b0f3c82c40d5825a03540138015025e15ec30992d7063e1292097c12d01aa312a096c01501aa184c1fe8477047615ec3f2812f0e5204b432a86710442067a11dc7e5025e1954557857d047504be309812f155511de06a861307fa214c1cc865508ee15ec18f447790a6184c0978aae87fb005406a861327de11dc28084b70af62d9c5d88c8310ea21e484a88f710de0ff47ee44b78ce2243c43381d90ebe10bc91884b68a034fbc5d586e90af631b223bc015004e035430984770af62d9c00a802701aa184c23b857b189600542bd8c6d02fe184c9f78bad185a056c22083d119e111de9f78477063f19c4486890f10ce23d418f4477a7de12945d68671121a42546148fa116c5100e215923087ef15f43674391830605fc59d437d860e462a06ac5d9002a03541be92d707220fdc6b881cf08061ca454b857d0abd100e5cb81d9183221d40c186e911f628c42b980f70c050fde1c880150bb203541be92d70c1e1c64433890f0ce221e447b887b114621d42db815b1fba172c20183f70a4e14a45cb8bf3044e0a8a1c8c0150bb20354622837d885e3a54422824701ae0df430786550e520e442be86710d7a243a1c8c16d005a29c43c78a8486fb091c06b8015155615f423b80831d2a05b40ad8e3d1b32028c28086131c7d03562ec801527de03545a88c4503b2183c43a8867212a243c4378671088615d42be8bc9186e2a5c08dc33b0235073e21987dd19020f7c1aa920081ab10bc00a93ef06fa1ca406b930f246206b472181cf01a90df600a93ef0c8e1a2c1be860f0aba1d7c5a28b3910f2060c43983908abb157444186bd90ce0eda1bed3ef16c630a43cc8c0882f71e0464040d581ae2aac2be847706fa390c72980d50b3605ea345c3432469157608e855c8c07126c8ed45d98bb200543a69049209e22bc39b87d50d164b5c9db86030ce21ae6487869f90ce00ea301c5730aea15f43018a8f0186002425486868d17413c3e7873710a60e6430782ab822215f46fa8a8482231954338890f10ce1a2c15581108bb300542ec86948d3b10449a845d98c1e413c08b87370f9e176434e8bf320b62f2234ecdf51665176630781170e6e4fbc12c869d0ae619c4486890f212a219c2ae85d88d3b0cfc0e946958e9a413c3ea88af0732180e1a087d08abb43dc9d9886e8a4b15ec19188208a07140c9aa446f965e0c8c58c43f18af60a64397922a87870be403c887d26bd0d7e19980f0863f16dc3a4877d02b60c7a083c55d020e117c98d832117150b360c093d92109071e14481c6808301045da8b7507aa0c8422f418197161bc45de41078842107c5c1404188761bc435c8b82804f041c2298015008204242be804b10b6246446680268083041c00a8181059a108c0208d87121e246443388cd1af61dca020c46f185201045d542cd820e00540c082cd0caa183c339890f10ce0d7c1db42cd95562eac09e8e1519062d8c5ed886703e2113407a890f07860d5421987ed059a184c33b42cd8ae615ec636833b0eda464c8f482cc8787320c43388c5015630220c0c3c30302195430786eb0ce50606237818118510f0e1e183f10caa183c33984e5921e219c1af43f1827a2d8c085c355089a) (q (ReplayFast.packedGroup 6 0x6d4624827b18c909be33082f10231078e0bf82a304de091ca038053076e2dfc5c38b2507960d440be8441068e078c1158d5717361f8c3028276876f30340bf826f076e501c82a8052876f30ac151c17f0c8e09be1378b9317de089c57e83d7084a05fc301833b02b20a3c61d8c83076e21ec43c9353114621cc1ff82a30e5a1b9c8028c3284df09bc5d7428f867619443a585ab11e60a3c411426f981a05fc3018b1506760c6c13746038c062bf45f781591726089c5e2830707ae09f4212817f039230ec328874b10461f3c8fc4603975e2c541ec8603033e2f7a301c8c510ce26da1d7cb7f0c062dc2137c16d02ba3afa0bfc3af04de05fc0bd8c468be319446f540e581f21984072417b87d210bc94087dd02f516e6396800a8adb10a494644bb97be08f461541418ca205021a3c6150455053622780f503e2199446785150b2e0d1c0a6429386aa01841c581530f9e331a137cbaf05260ebc25d833704dd12ee1d78d710ca22f7c3a38c64875f3a0c149c17f1891068621c8421052505fe6378baf097605fc32c81a118c9039628a89f30c9616e407241a18ca24ce42f84141a81603dc33285970281067605a80f70b2e19946f58141a3320ebc8a540ff81ea22b433288cf0a2a165c2b681a1033a452c08c920901fe441c24681408cb349ac0bf84bb233a319432885f18cb20a0614088c488c71454334417f8d22118c0bf43478c9617c48a5414d8cca05320bfc69108a601543288b650d7635c4606832308a60d1c5ef817f18550d1e1a38cfe8d774a9458a46b19a8e4c2a0a6c1f10a2a03dc10785970c9605348f646af828a05840024695887a09c2334c2f10cc2165c4f9914b075e12c4334469188a601543288d71181a10f419182708cd304648e94659864602846b88c0c822b1d4408a46098aee343a169c50101260b4a300d04f0faa1f4217dce91185509ee02a80530c02196413d8609067619a41f587dd190201943a2840f082a0d64031807f19aa0bea304c2030c111a2e207841506b239d2304cc0d096e0e14635427b975e180402a86590c12030413d42afa42e058c958427b883e0d8499c833b18562d941a8844f055e0c6c113827b08160a6c422889d1a3a22e2304c2030c122eba334c215166d19663008053039e30345d786af0c13467402c460197be18045d78c0d05be3202300cbaf06c2182421d83090c01182630181cf1819180e21d830f04e118068b38a0880ab0154632424586660a0c12245df81e6009229ac629102d005e8d393810c46198400b85348abb1f7469785018fde3774208818d032203ec015926685a7377407b818d032200ac09b42318fae10d42b5823109b60b4c31c940a86ff10d41bf449b863649da138c42304e1015602a8c48848b1abc22782ae80ab31bc25d805300aa0914231c21516c90dfe311837e848b10f421a848f18561404231405580aa2d94122931718d509165ef926b1856377407b818d032200ac09c8c59048a0f3411e870d06f2121c3048ff91fee20447f7405597be0c5c21d843500aa30ac24d846398d6188c2ae8c0d0fba0fac1bfc37f08c5126e21d850080ab2f7c02a8f1918d501561f2843b084610d424d887510ce42544628cdd08b203741e98c0d0fba32041aa8d71237e0e2c86b805505623d1409c848718b117760a98cb68a9303cc9b744bb98de177c10a85df233a2ebc2a480f901820c8c3978c83078a346c43d822511da016460684330fba35c41c583550bba12ec3588c588bbf2f7c3a38bae80af026402b41d58b3a18a40ea45dd8aee35322ecc16502ce009209cc59d027115fe0ba8d948abf02340f543958c460e522aecc6f263a219c4628e8e850b0a14933454986462822294c6210f0514062118cd1212a230c1e6832908b112ee63584b796ca30ac23b8bae8937422498e81530432303223bd32b19050ede0608b92875708b4012435b9bba03dc74691e92412476a13fc35b04fe2bfa1adc317061a2b0a18fc7110f6d0aae1938d6680a72c54956805284e34c741e991c08393030476f8c8283074aec6b8417f88760f1c1a887a7033d014e58a8271162e2c3c365923d00a6487c94c872d085e193c9189223035e05fc0d6816d005a290475c417f957a02ec0bf4053962e060c587923d159a1b2c94c872d0c9e014c1558747159e486c56a41838d96388494c86d7244208d40b680d703062b145708a4f02c61f020c1d2991ed6388436b87570e461c9418f83052442035c36581c9030605b499a8abe863f111c9bb8cf884e309c458b8b01161e2b3418f8323247a0d2c0c19330863f2c04587835b159a0c7c36581c886b72b349058abd0d9610f41ad8e8f15d10d6e9cf88c4863f0c8c1968a4284e32c5c1388b0e858f468416342f586f632a2155c5770afe293214fc28308960d6a138c64f00a648f421a86cb0c9e20a441386d7092248fc125880b04e20ac4051915084e309c458484871e8a1e5c7b4427182da3b547b78487002508ee0b18adc83bb077456986011489077618b83191495060e05d80c1148505fe56d8a5506320eaa0bbc18302fe2cfa013c6bb14e9006e00d8027002a31840ee8c67187e20b46c38919119a05da0eec01b004e00546309233184a07745af81830c1e08ac74a8c048457109c1e588d883bb16dc0c1860f0caa43dc2208691110a28b465c8c051082) (ReplayFast.packedGroup 6 0x7741169143031a0b3621d801b002a2c3c5898b1704f315ec32a8423062e43ca116c73703bb114c0ee822d04f220b40e08d7119021084184827d0ca21cb43e38c6684f3108c07480f704f22ec45d38bab0af6195416442799c2a1bc463082cd119509de44f86b0845b0774112c38503cf1f746b883eb224609da0eec45303ba079c110c35b07c5079e2198d5500360b7a0eec1dd028206420eecd690323006c0bc40e38ca2038c8f2418d88621fbc280840f02ce08b41f5838882730f3461640f7a62e03dc3328ddd031a064409c40e98c4603a40b380e9032a024c0f341398b2e452c08c919902724822085caaf15520b5453840af8b0e15f45864041815e29ec02080af150a1cdc8a1842302e20e6432a8aaf0d2e0b22057c041073202bc5da86550e6e042c9ff81dd17c102be1cc8655087607741cc82210caa17b40578c0484430e6439b91430caa319c057c57d1aa60116433890f057101060208453015e1dd4281804514f62a141f587dd086610ec4168423202a11740a988c5071e219c44f8225278629c4394827d155216e4985404588a602bc3ba8503008201142c384530eea140c4168b751a92247413c93fe808b10ec022882d1a922e0a022c7dd08660fac21d882d08a6077480a865502a6012c1c7838d02a20654311840f008902be0578a7b015e2a145578d6919021cb4538805b155102be02080af176a114c110804b17c219543ee83eb1ad2448c6408bcb0e5a2dd45eb8bd1017213ba110c38517c102be02080af08a60b740258221181d0ae630386708443195418a8b83258604c4433872d118a243c11083c50c0e19c42b985830afa2ff4602871b0c5223cc8fe82b885bb108c18a8663181e2e0c13e92c3017221ec433886511462314069829b044230142be826902450b364608444856b2314433832f278502be0578d710ca2320439687dd07d60c5422982b5009619540988bb1174e448c2be872909de2e7a15acc810e5a35c43288453070a0704132c05b18cd02be18a843b08a6108c80a82eb02a6232c46080af088a012a057c3eb1cfa0d5c20787dd071e0654311804583d6011405741dd905a108c353404180822b6c0208a5503ba01041898ae907321954416914302162c3c57a8af11232233429841dd86261dd4229804103ba2954574845304ca0ad432a804a856b10ec4168acd08421a9a132c7dd08660054005872d159a04c613e867c8083010453d804106262a1421d8317105a006c22991430262012c32a860f14e210848784131905a006c3ba845322860d2c18b8265151a175c84288cb26fe1604550861f1e910106189882d0b0e01041cc86eb10b501061898131105a010446588c1074904c61968587105a006c32884530cce10cc3ee940b0e5a1d4439f82b50096183c42d85b30262244c48c83c5079e1d6442188cd0f3e06043858cdb00fa20643328ce7218e18aa15ac82d00361944a05872d065a161c13282cd1192232c42188c10f3a0ad43ac82dd0ef50c4e1898b1715d20b7e39b8d6919022b6c56682df161d0c4e189835f0036303c32883df06aa1f748a1930486bf114c00d874b1ad219446aa88f3104605b420e87d525b2012c32a906d194a15cc1d943138626303c1adcd710ca2006a189c2fd00361d2c328816d0b1e208c652815b101e3b0217ecd6900350bee2d793cc85eb0d4421f836482d70d4411e8cd1030a497a0a5c1cd1a5607fa065c23d07e502565928227166d023e04a808f004901ee0a3912480ab032c0bf80cb086a01ec0b581f100aa0a0c19986b501ea113c0188cf31a720be408080c900561c0403c84db04460bd431b93dc80ab05ac3f280cb02d601ec02a81b50e6e042c0a58d7502b6312499c84231c5611620b5c0cb02d60cf491a807a82d7032c03d82fb024e05ac199805516ca31240da8c2b02fa0bf432183131de50bf6189815b1d7d049e885833305061d3420c904f20921f6431d807f0e561edc3dd802f0df6049c17e4313865231ba17dc16b00f601540658b650e6e052c0da8d7526ca3124140c423050211620b5c07b01960d7c03d835500aa06d406584350fba0f7c10c91bf045e3204347816b0e82006403e881521be0efa0a5c14b06520c3c5ee414b978a0c4c623407b819601ec19e88af075e3a0a03dcc49181a0154065835b076e0ccc14181b505f607c407a844f00620be403d814b1b810bee61581b5086a22bc0b6815d22223b0c5b282fb02fa170411543b7891e032a163d39b058d0d6e1ad82a301950ebe3a6860086b7312402a8c0d17be31bc21d831705290d1e34e846c80ab032c02a82a386821dda02ac0cb02fe032c029926d00a9078e0a881e3011a00aa0f1c0c502a213e436a8549005503a6969815101d105fe06687550be1032e0bf80cb1ad2078a13dc09301f5078e0f18bae84ef168c1ad41e382fe032c0e78c651856030421481e302b6080443a90950b4609dc1238c4926720f3c9d84277839e30ac5b2936502fa12dc63584e10409078e065817f18ca014c4b7827b1891036621988b701b1050e19d876d0285032e0bf81e31456032c5c98277051e0eba065c17f05460d1c010c74b0ca2208c3ea88f30b564a8c93c80c3019600843da434783c605fc5158bef036a09ec60042a382fe0a8c13b89ab1aa90a8e0bf81e3145631248ce831b04e109de0f1817f1456))) (q (ReplayFast.packedGroup 6 0x334457a423187c6330458041dd861a05a455e86550c1e2d4421d8cc080570104015819907e6077422982310a420e32118c39902fe08c21f9c17b00550e361fe8b1286ff0c4c55043578622128a1a5c74714e10c66052833d02f509de32b8d311106219c9618ba6833300ac13b8198855b501c00a427787ce1f741bf817a84cb1c443d487af03ff43040144199a632005201cc711007100ae0a78041005606640ff826504ee10cc3ee8737104a1cb402d8baa84ef06640ff8c6084cb2d2c61c82650cae0fac21987dd0e6e20948918b910e5a0c64618426587fa2bea118c01b161507fe0cc802b070a00520cccd690055042e310838c8057053c015810b094a4c6400a8c81072a1cb40e082651895042e2529319002a20b41ca8b970e8e30fa015c02b18da00ac0a78041021606640258c4503fe0fac18b84430cae108c10e9015198211742bd858102a6181446183f3189907fe00d82ad1615078e00d8b1283332d2c5ad857b062e10ec273410b8056053c0208b630216311209ed09519b2421a085c317088610cc3ee914300161cb409e8423202a11740a98b13175623141f5827d04ed00ae0a7804102164c646258b67002a188c1f5815108761f740ff83991a5e078c1828231033213e4015828483c7108c3ee83eb1a5e0174311901508ba054c4618cb7212a078c843828502ea157c50e41ff83fe0c245d841ff802a0fac3118b670fba195c0a8843b0696108c80a910508ba054c2b988c3118a32dc84a8867082a082c84381ff01ba05d405a92891b0207ac258809300490d2e21d834b1e920d5c7a743f3813242546fc81ea8217053c02083f32632106c00a862307d61f741ef810b0832118c18b910488c715ec24e410b8876001c085412d8cea2bc4096441b802a188c1f587dd002a0c5c21d841b0832118c211845c8837001c20d4463919623040c78b58883729848488b2887e7053c0208b51263200541f9862307d61f7420c93bb187e30dc24386111ecd1066253859d0da2026428480f301da46842ec838e87e70f7c54b438d8b2e0e321efc58709110ede00d8afa871b129c04c83a90a1203cc076838c876719843288462875f15ec2e743a58cc2165c950430d861a0c5c1848b26861b2d3c1868b1e8727061451641dda4da0e620a7cbb5010b053c04284ff02f5009e30885830ce1007e00f8026810b01040ee808486bf10f432b890d121e4254433835e871b123401241dd8e6e07748a1873716620e345e4435fa10e082c1af9088871b2f845eb83658af60aa2042c14f00820214598435f8d5e4f0a042c65707d610cc3ee8085104e3204328872d03ba448c1af40858fba10cc32b83eb010a47948918c810e5a0d7e5ba8bd717a20c6606083138aea13ba042cbc906262f6c042831917c1017631187dd08660fac1aa8c950ff228ec8df838b00ba206218ccb7500462f5a042c7dd0866002c3a8873f01090c4e21e844509ca0c62042c3eb0c461f5c1b5881900521be418990b902ea421c84a88c3010a0f3488b43198c0e11141528919030a0c620eec1dd17910d5e2e2901486332334042431387ba066c3fd83bf0e0e17fa0a7c14f176908b639b81ce810b02145db4189830a287a042cbbb14262da2020c085008206243a18bc8831302145da8085029f4c6418940b1a80e006a042c0850fca02c2042c0850e8602c2098c57d0a0902c6098804117e5021609880850bda08b2042c357008204c45f9844903e210bc1af800f0ca21ab404286650a2a1644254864b031202c41a4841b26ee053a042c13106ae2ba4542831900822fcc217835f0ca211245fe8617010a0d2423480a3049637fa1afc01b15c22b9c3a38abe86330c641858b8086af01040988bf312f601040988bf3280e005400d8ae115c6291c55f832f8afa0b8e32a804525850b5630f86c683cf243c22241418b0e2162098c041028204c43f283eb044a312c3f7855d01ee079c2078c3f085215b406088a5211e1774100413182821d0c0a083eb00820b5454b8c4b0b0e0c646b88c810fba18dc31d86510e5a30fc9dc8131172e001c1cc92d70c0e13bc2758c37024218a406e881d0b7e150216ac0410e6e2a5c5cb851f02621cb46404279895e3caa0c6c01b160105060c6804104f2050400d42798fca2c020f3c7e5172d0636020818d2632006c0f38e951495079e219801b03ce1f746b8873719021cb43a2873904f2472c561427988920fa480892010f4a1ebc3d88359102a47ec01441e7803602bc1f187dd190211241f4872d20220c14098801b002a2c3c5898acd0caa181c1588671071e243c0a9886721f9063602093190036005452a8b0f16022c4c2be84490caa4b2c5668393003629545878015162619542be86751226219405d8665162e1d4c3244041808206345da40418082079c0c682d505c609e4196c82d181d09e621d9317181e301413c8c0885c70b540f3818d180a010421d818d254a168c5f4811117060f349d8427b8fde10446ee886b24ce09ea16ac04101ee079e0c681e7045b006c57441e7884610ec0c68ae90bda0b8c5c18867061223141ec8458831b0634020822d05aa0c4c1f5855d03ce07745ed865517ae2f8414c8b748627006c56d42d581d20052116c041028335a40a041dd905a2f820c7c611031d0636020845303ba08b48a182d5031a0b7600d83e285ab) (q (ReplayFast.packedGroup 6 0x2ce21bec5971f090db65c28c1285ff29c42be8ba6841b083433a42f987923d82175cd4300810b863948aa8846f50346418c0283032f246298bda81a708dc0c0802f053221ec43388a3121e11141708427042a034c1758c5317922a5c5cb82f384fa0c2c05c822705350bae94d804a81a700bc14c8867121e1114170842710ea0bac3318c5317922a5c5cb8c1904fa0d4421f88b90c6219d4297857d1896034c61f42eb884e2eac5ed8aab185209f468b8351087e0bca170cbf318a630220c0c237042a114c020931d10ce243c222804b0cc6231429581630846060445680dd05c20bac9ec8b75202a24740a0857d17c2034c36142e188a61b849da901485334c745428297a5862e0a11bc21500824c742138867118a243c07b8237088a010414b83a307a6116a14bd2d9008214ac0c042378fca08dc98b8c44846f16dc30386550ba600bc61f8b9717e6485c0b1887510f2219c47b890f039e19bc27d8523186e22f43148d8e83d7089c1be41cfa65a311208acc4b20a230da017c361005e00ac303836102f6073c08a802f0056195402080850ce6246446686f116a1073e08a8361005e0104594411586c200bc015808502f6045430384430caa0a943398185121e246443388cd0de24f7c0a98219183104560e78361005e00ac2e98114839f0d84017802b0caa19cc4878867010a110c152818502f62e2c10c815321122e5a09ecd710c7a4c6464087dd102e20742a2813d0f5e48d209ecf6b0eae1acc39282370ff903669cf8a88807f306422081851cb100be01f8215005e2ca201fc361024e0364017803f070a045201fc0d9005e00fc08ac607175500fe32b802f007e2e5c08a8bb126322bc45d34115887a0d840938657121a243c84a8867041242240ba8153098d036632b802f042a0d840938673121a243c48c909510ce23341f587dd02a2036421183f5210e422425b80dd02ea054c1828e7d06da103c17f82f917161c046c58cd103d6188c5d540d986c2049c0a886570ce6243401780d9171642546688baa81b30d84093802f172e188c857931901ae3a5c02ec729174d00be02e802f08660d8409380d90c0a0fac3ee808f104a207437b87a10f5e22dc90040d9842a0d8409383851ad24fbc339890f018f4e7c5af405d842a00bc02e931916ce008c5af405da63200bc10a803f169e4b0414c8b48807f0d846a88126805f01742198361024e00fc1f587dd070a073c6b4808f104a08c439c802f0c0a20743e49200805f043432b867307ea243448780dd212a219c641802f19a23182017ca8d005e3092047c4330fba209c31c8825102a1f34170403f80ba0d8409380c7007e181c1c28c44807f0d8409380c70cae10cc9668673152e243c19d886727fa4f7c0ec808f016a054c3a581150b5619448f280dd0a9615343e787d92602121463a851700fe110414b80d9183231143fd803e818f10cc1f39258811f2a5c01781d880bb023c1b0812707d610f4063813d0c0e01720a8c3eb08660b7c10c405d8c0a0d8409383eb042231b40a8805d18ce04e44d1413d8fba0d8409383eb0842195c2198673229a0fd4487830501ba219c9ef8c8302a639f41c7836d081e0d6417f82f90902002c63340c7887a195c191940d19824054461860502a604f2047c361024e023c0638aaf215e312a0a8c7d70fba10cc08a800b0e7e0dac2b78818818f195c965857d2632319a047c4e70c22181c3028361024e195c14c852f09ca42bc3ee8433187e311461b8115018e002c0a887d70e7e00a42b7808e89cf0d8409383eb0cae4b34339890f10ce4f7c64181531cfa08641ac8361024e139485786570ce6243c433890d212a1f741b0812707d610cc0ec8c19022a002c2208cd10e7e0a94622802906d605d431185990bfd139698c8aa889c3358493a44db8ca6145493a44a78e36026425382fa89a719842b484a7186d12de24f845c895f02ec05c8b22871b061436c42df86aa065c2ec81c783ea071a135d03b1fb209ac128907b107e401a0ecc1d9187d0a5e22285b7238908863d88824824f0774110835b08ee0b7c14b812707c50b7e110836103ba11dc19980f104420d840ee847706660a0c4f2835b05be12bc1c684448963061450f857b162d12be00a8b1288ef11dc1ad822106c2077490f873707c511de110836103ba1a24110873706b611dc05782df04420e6432a8675071b243484a838d157911de8a182218442006c00a82df039e2af45898b0f159a11dc57a44ad95de320c56044a98c0e134a110cd690441122672c82a188822bd2110c36103ba4c54110836103ba0b7c98a931900362c5c00a93ef00362af400d8b0105122bc448c88cd14262b32144c01b161d03ae21482a127f9031e14480eb0a32031c05940ada226475c056446381f20ea208ac6a10d46045220dc65b0ce11066976890e87fb008c56343f38a1e14448d38c7528050c66405838e85fb06e436e408f811e12b468840af8dde02bc527402f8b560cec219874b23ca1f843ec807f1bf625fc3dc86fb005d053607f814c85bf0d8410a81dc84ff0fa418c41dd83ba32043ee83e908564a04052840f27aa46fc66142318d4a1a843fe41dd84fe08c416f81dc84ff2c04118c2fd03bb08c41f1814f03ba08c45809143059908c60ee9143003507760158655029e01040ee844306b6181c13f8230871b) (ReplayFast.packedGroup 6 0x13c2077c4231efd038641682c881a713cc24b406d905a1a9a031c2450081013e21382b48047013c070802307da10bc91882f91715013e092825100c6008ca0380d7009d018e069825104d6049416c86050c0e2aac011842f005e0fb407794130e36120c17b87c30fea018c94b86390c6e0934422806c85b30b6421282b481a70944135812501a6008ca0380d705f6181c3028023280e035c05c842f07da03bca09871b09063a143e18e9909da0bdc3fa8063252e18e431b824d04be39da17dc0b90c523a5a069c251024a034c0119407271a035c72f42d98046501c069802f05b22a140119407085e00bc241814f034e301216cc0d7005e296405c8b350b3615f474942d5885e003c47984710e7e1c5416a42b582c606ca135c02301a6094413582b50c22501c16c8b590cae1bb496542d984a22a8215ac61115422d6432b852f042109ae092825100460fb42179259056a188c01183ed085e00bc4228f1904d50ad6011940701a60ad498e8867121e4fbc33942b581ae034c01782b509da195496642b594b2051c54041efa3ee2cf40f7426b84d62282092c251024a008a136c65728224c72128c02307da00bc217923108ce21147b08f2f04a209a46bc42658c5a39420d9c657083219ca0a3c65701823c9a02bc3ed00ae18a404c92a903da051c0d940c781321c6c17d85af0c52031a119c313186d07365f981cd189500fe01f8c4483ab02340ea413f827e0a6a10dc5750aa105061e9826c818f031c1c68fea812f2d3c0c78b468047025c011821b01a62d440ec865710ce243c33a8547152d008e0a08023021600840a0c0971896025c5cb8097004603740a08a970437034c011809701ba03e410d41578cae186433a8443121e219c0ab421b805e4b045a8816104161a7c441416188862f220abd31d029d042e2ca9186818f1c6c314900d07ca0fca055c51505e2042a04bc02301ba025c0558657087a0434105888310ce055c64180c71551055e05586570046037421e820b212a230c88b810d012e00bc1e98a64818f02ac04b86570046037421e820b212a230c4418867278602d4211845d021a284c9518a948157055c0698097005e0ad453040978846008c06e80970cae10f410590951186445c22e80f907a60c3c0a7409782ae025c01180f901a6058406380aa82c300bc58d8b351c2a053a063c0c71189025e010802301a603e418680f901a600bc22d8b3880931654328874b1aaa208c3da88f321a6102c3ea82648047034c017802302c2012404b8b1f14ce2e3c5bb8657041b15f4106409781a6008c0b0804901ae00bc5a88657043602e49658e350a7a15f49ca8bed012e08cc232421b81ae086c548404982c22e5c069816105b24b042ca85150046012496692cb0b06134c1be40498046058416c802f14fa4a8c02481631da90b660b08b9702c2008c16c8657152e4b3429792cb0b0630d41d4837d8c0e012a16cc16101a6008c5a78a5b258214ba0b0c16101a600bc15a810d16510ad60868a3f07a62ce20b0c02314e2008c15a8161063610f493b8aa8856b058401182d914e20c6c21e8423056a117216cc161004629c40178a85087a0b3c55741618046058210dc0c11cbd05860698a6082af034c594402382ae008c0b086110c0e31142538c3682c3008c0698161005e0fd443d886711da243c10d8c4b0cae2bc461f421b963e2d3c5a480c107e105860ab80230c22181c2cb851502c20ea4622416189a630c20abc023005e034c275408182ea0f1404081ec80bf485c695856c80470df4011805f087e03860178b8280bf017c21e842080bf017c21e802f0936301202fc5210eea10f432b810908de184425b86f1061209f44619105202a163484a88a702ae058447888ef210e082c496805f01c2118410d869b0d321d6c16c44b7851e053a237c43d0cae0c6c660438d86762e6211bc3c70719008e1be8657046e11bc01184b7098e2e9498e887510ce42544879087088a13ec0ba8ba90f062e72263c43d02c60ca480a44b7846e0df4237843d004610860b1831b20290b3e19182ce8047108c017802316f62e042bd84211041008e32b802f096e19cc33a8c0f1426008c2c088c317ea425430390870f0a2ffa237c37d046e11bc21fc423263a219c462843e88df11bc01784c70c0e18445be83a916f1131e237843d005e181c30884c7064640540c383a91811131e3088607005e2fec1d48c06896f10f40178919119a1084920446f884610f432b86b7054a19cc1e28175121e219c8f381fc88430c6c1948b8086fb034c1be842088b71b8c167430d861a11ba1bec0d316524c7443388c5015508de069802f0c0a0df411b845b0cae19cc487886707e9116e3028b33263a219c4878623118e2d2a1fac3f5263a2dda1facc8327be058c5f64237846e0fd427285a308b50fd6069842101a6181498e8867121e231c3118b62846f181425b837d0cae10f41fa82a5098e18143398919119a243c4338109005e08dc6609089278626cc5c083170d5d12de30280d3084212dc33b8481a692243a1bec02106fa1814069802f0902139c275d2c10d7219ca273c4b709cb1814263c43d0cae107c1e989f0896f034c5b385810c522d62240c02f06fa15cc22d8bf10b0218a45f5445b8c0a034c21184210cae45343398305121e219c88793c2887f0f4c97a4421805e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3c5748acd242e16dc0b1886710fe050c48786710a46332c31a40938c0e031c2d585af0ae6051432a81470ce20d044578435209e1d341bc890f0f9e1f544338157278602d416182c5050e00a438887b70dfe08e40498450818f008406341579bea2ff2063c2a3028a055c38d8099018d055e30382a30caa174c0a381570aea2e9c602813b0d862f5c0bcc30904e1055e2e98c5117fa2e7c2db81430276149c02d8bd0828f19c448788672112061c28d8c0506022e0a0a2c1450ba6199c0f2818d0ca235543a5841d10461f3c0a381fd10f223dc6fa911f15b9051e0ad823a828b00840a285af0e36026415180c7a5ee468406341458546181c32a85d307ea21ec43388a3121e19c42b9813b028a15d461f4145985e2e345f58bbf08521f4a0a1c1632032485a09dc76d028603e49f340c78c0e031a097c90d121e42544338cd106d9046e98c8bf2822b018c328814c81e307c405f85d300c6194428a8665042a37741b3864b22e209ca05fc02100c502763a590f480c702fc031801b006a03c404e828909622bd2078c01503c50276919809c817f00d400a801b162602741a1937700c600d400d8489030a111448782a310ce12b204ec0630cae00d400a801b024e02745878b1316022ba421e841f046e2bd40788b170af6149430c80bf159903c601a801b01e22b3401a801500362c3c03184a9028d03c601a801b00c6195c00a8b13024e2ba420f823704c62bd204ec035013a00d400d8adb16020a8c0bc4063806a03243f280628193006c55e406380c6006c01a8abc80c70324078803500362c0401a80150036018c08a8b1107fa04ba08ac03500c6006c5878655006a006c08a8af1162d0456487886719062b32031c333089e03d40f88035002a018c46740f1819200d404ec01b013a2b6a064c035003603241828341067600fc0788af915862b4c088c27d044e0722078c035003605e456d40c9819200d400a811a8193032401a801b15b62c0401a819081931d3401a8127002a199c0b686e70c560de46cf409d80360b345804063850609041e1403f83ba01045594035804649b4011809d019a008c04e833301f2031401a8063091e03c404c86290b3a04ec064803f09f24bba078c023013a123c21a8283006a018c1638c3727ae30fc01f84870c463d9a077c2bd026d0276011817f013a167401180c50c5200d40318657054630fc625857b15e2055c48780dd10ce1b4401d803f07d61f7410c83551a5e1764117849903a9027601a80630cae008c21a82a3189630dc61f93d70592121c28d818f17e6243c0cc87dd11ea00fc04e81ce81970ebc61e8575186902760a98e2e806b018c0118035019a008c199809d01f210f421180cb01321674077813b016a4f0c43388c508ba0ca409c80f11815032e01180cb013a0b2415440cb80460274165865702120b2451c835f0ce900d6011817f00c610f42118023006a15cc08882c901960c1480a845d02a6230c462909510ce421c0ba811507d603842bd931d180903860b18c0e81970b2431480990ae610f421180cb01de0ea4070857b028a0c5c80a81630c0e00ac602414587a6053a070c573019610f41648629084602641d48421087a302c07740358046108c32b81092712441433a8305121a243c3bb909510ce421c9e19089028a00d4070830f0435038684a90870cae03844e980048437273c00241158132352a065c43d0846195c1e293850cfe4fca031c06316a2086c182842300460ccc03186e308ba232c460845b0746111401540638046086c1998341060a018c3f7926b1bba09ec98b80f7086e05d42b9859d0196311496b86070cde243c489886711ea210c61f816306de045429681ce81974f8c32a8bdb019630a210dc3a500460df4066837d01f2008c16980c5043602642ce813b019208fc1db93ee847f026407c859d027602d49e18867121e008c04e82d30cea0264011848f047e0f345a1857b167d086e011837d013a0b4c1f8862f16be2d9c5ac821b121e219c47493c3263a182405a8d3f16710fc61be8023013a0b4c20c8675121e219c8448153278602d407c8283086a1b1416283f10d1632da1f8c48116710df6011817f06fa0e9601182d316a10df61be802305a60e9432a802b16622d9c1d1831708b50e9601182d306fa0fc433a8673074a0fcc1d184218c0e00aa1f9c3f308b50fc6011890f07e2219c32a802b263a0e8a20cc4550aea15ec5ab43f18dc6108c48c88cd08ba0fc45ae831716590fc637184231232233422e8419062e15ec1f8814e88330c3c59743f3862e2d9a1f8c4810ce908fe199859d01f2123c09d849f047d0ede27c8528875306cc2bf82a48303060459843a5965a15ec59743a380c62ce21c6c4370dc64b441d1427b8a02032413d409d8b461db407c8809089602721bec2a300450d6e06285de861b16ec2f740cd819a165c19991de85bf0f7416f414d81ee053217dc015076d0be62138fb0858f46b416342f7887a116216cc43d00b1072621481c8813b0cec2e6406f813a01ba164c71d09390ad6290875c853f4f6428f40b1836a02c2057c0af00a5068e3b881a282c310f40b041998ba60662142c0f3074909ae0f9829e806307c40184251829e2eca126c1b506b507761b081dc824f0d84093402b86c200aa042c361010903160628284803706d400d41258082) (ReplayFast.packedGroup 6 0x3e8459c4089804200ec2178089024e3024589801b0ca2056c4138c8b0f9e21e445985ed175602ae212822707ae0dd2044c021007610bc92683ed07c209fc19e8845175630241138f1b079230a2034c42701821cbc0a540578ca24a8c28a828504dd0086010805700d220b4044832d1ae24c643ee8c81024e03a41ca83eb0c76319c396862302d2070440e8657018246bc18986c918b50226034802101120f8c1ea80c50bda070420f882d00ae322c43388c5033e2f84055816906360bda055c663089e03d44568217185a05d43b0822a8113031432888f306c201a441680570042188c0448169087a165c28a82850cc202ac17880e10422046498e826d1bd6441c43c81750e7e121447b836b0b9616d42fe40c580d220b402b802105ba319c0448169087a195c98e826d10ea05d484a820b01ba14a438e851b18b501a602b80210076031408d82dd187e188c5f9802b0fba3204074839507d61cb40e0881d018203e496091af062601a461b40c580ae008406282dd07c619442cb8515050a19841788119220e12140ae8613191621e447b85d10b961f3c2da9121104d031602b80210c460314479865101ee1454142866102d24b041788119263a37ac43a873f212a0dac06385fd0ad607ea062c0570c460084062931702d24b0498e887510ce425448780c70ad604ac31c8d4501964f5c33840c782ea066c1048441183103160108c3f0382320c43d88a301820d84625872f0399022698b8057804200ec252402180420a3c0448057004200ec0c18c0880af008414780570113022400a405780420a3c08b8057007631845d5808d8636016411383fb0391015e010803b051e0bec0108057011304743118a011476066c64a87f90e364b242704021811a02240108014811b0a8c04680891e324ffc01d802b018a053c5c18be906120f3450480211809031604680891e3203145ba8bbd06a20f1c11382f8818b02240469317018a2ca41878694818b02340448f1927fe05e2046c2a300420232049c3510792355a046c03b00562fcc0448f19011a2dac0628bb6811b2e5c0a28c3e8113008401d802b00362c4c02b838d1812318402c82a31755015e622803b80ae488402b80930caa0224416803b02362fcc16e8c3f02a215ec60c86070ce22434487909510ce33440ec824516a100ee044882d0126058c30383610ba600ec0a3887b10f215cc2bd87910f36228c47b8c3f039e17b432884850382074c88340898126022409380c707c6322c43a909505ba194402b813b27d205340b440898126015c04680c702a2024c0448169189610f40b58c2c818f0cb45f8408d8126109c1b080570caa02240b48c4b087a05ac98e8c2d10ea219c84a88c5041603741208c0b189e0702044c21500af015c0ee8089085e02340a7804115d22ce400d815b088619447228cb2811b022421792310112181c21780c70036194404640c78112015c57a87e526f22af2046ce451be9015e044929b011a02242e980c70082323c13f843700ae2fa459c8bfd0c0e06142c08a2c818f0224926833d07da02342e983610fca10bc6478845086e015c0638bbd1662061413640c78caa03ac0638c1f0b02146a075cb451652109c1e4816304fa089c69082f4811b022494d808901264934182833d011a09fc607408d8e86109c07980eb011a09f498e814310f61f3c4519417044e430a075cb2716860316113835107920be2046c0c7171102260498655011a0774044882d05ba2c045e48bf30ca217b4307906320b607043c8879b16a209f40ce80ea811302340ee809302760b745f083e3065a17b421d80890381023604980ef105a2f8421d84230c0e16dc0ab816902d630b41f28187065a4c64640821908660a4c633872d02ce059402d81c1018a0ac415e835b0bb2023409b41878b6e181c416865506c24c740b1887510f621e443388a311ee243c2e58671090a15cc0c386510bda441c93c86cd0381061e63382c9256e18a445e8c0b1abd05ae2db860726f206141968381145a4c643ee83eb0fc614d4164415788462f8421d8041254a377498e8c2d02ea21d443383c706a222d446282f90742093c22c41438c0e37d2079cb2f17764de40a740ef82762f240a1809301de30fc98c85ed0236051c01d81c1084e1e443cd887b04fa228c14e40ef81260f943a3857b0382051c21a80c50fba320410c83550bb20e2c04680f3056203ba0a1c13b0126055c0b48c1919a24254486888310ce00ec30393190285055e09d804106c203dc61f857b028f1954022803a82871954338857b01962f046098629088616dc0c2937907022fb43f182da8277024c62540c78792031a049c093145604ec25081dc82770a8c049930f012628ac1238647280e006c574813b02862b045778ad1028b089c183827d039104ee2138ab115722ad409d835107920aba0a1c3c9018e2b6a09dc03f044e2ac2063c44302d5024e0498c810e8a1cb439b87dd045a35a421986550ba6031c09383eb2246023c09d857308fa088440e86050ce2243c433908902a632dc1c783590956475c6f3413b8ba6050c30685d302861f8c093822502761b8c0a28c250bc22d7a0a2c6550aea0c045c583931651050e5cf8c5100b604ec04240c78e6e1f746b4801b0caa30fc5808b970c0e0fac8918301186d024e04982a30042181c0b686550036)) (q (ReplayFast.packedGroup 6 0x12401080590382001c25286550bda00ec3038c6700d315f4553405980b200ec024801f01724b0c43d8867114623142128c4b0642089c99080aa80bf181c25240598042007c4168a97009202e454b832505220d841a78e4b229e144a01dc02100922aba00fc03b00b2007c0ae861303a221c443392f8803f007c0248021263a219c4878acd000e0e642f680ef0c0e02bc3384059884a00ec05c92c310f621e445188b3063a058c02c403b885e007c1b08021005a04a400d8c8b0bda194443c8075104e22cc01d401f9aa2007a02cc22703620a6c39683ff269a505a00fc05908a60124010874300be01a498e8867121e007c0638b29000e0e649f782b8803f4c7443a90951e96007c5ba80cb073101a60248069018e0b8c0c0873b16bd01a69618875212a3d2c0248bd700d22f8202fc74307da10bc02480210bda003c23888f30ca21cfc41387cf00be050c5d5862306d6206c1a486f908d217fc21b817504da2ca202fc42f0ca2209c3e784710e5a0fb402c91cb258621e443388f7121e050c02f80270c22099202fcbd105aa2f6a02cc04900420fb402c90b100ea017c5548069155d017e010842f0e860164223846d14c20fb400784710ca2209c3e781431556188c16a87f510360f0437c8a3b0bfe05d4136844115190166010804900b2017c554807507320ad40654075804229c202fc0210e86298402f817500e9016601080490e86298402f817500ea2aa402c8a7a80eb0084217800f0ca2209c3e781431556188c2b5405f84ba09b202cc05f155d012603a804900b2022403f801a8113045c56640598522012405280750042085403f801b01ae00540948abd009603bc044843d00b22c3a044caf9017215f4729841b0b36183457b404980ea045c01080890eda012406b805d05fe2e9c09a8657042a2ca209ac78b0f122e7a02ec02100b904761198c3e8113047409a80752586219c4628137064202240468c251a4a1a545af413780ea1db4010811701ae1dd409b413ba5e6247209bc0b9059620c44a9892d0d26396a09ac11d014a008454b808d1551047603a807f813623cc3ea807f009104461f2807d198903be32a8b12814b4c3c03a40a18172459203ac02100ea0e6482787cf028501d6077811d27b201d45ba92c310f2219c45988c5014a2b6c00d83d50142056404d83f906e1029603a811d01de4f640528b752586219c4628089177a00840888f1917ae0cbc0254089878e0222088c11d014a01d4010809b0f9e3a440a18111177904760528bc900eb0294077829f023a01d45cb8acd08760a5208ec0ef014a0a7c0108075172e107c21d811d174e0bfc4f780bb094603444338b2901ba231422c92d5078e2e2a08ec0a5172e008404d87cf1d22050c5c581119e32012a03ac0ef014a0a7c05c827d084a01d496140f79e96495c44140a586c2024405294070042035c21780ef06c2211407b873308ca2dd207bc73d16d902962178361014a0cfc1a340a5a80e03bc052801b263a21ec45180f7159a0c2c08840f7884e0bcc56240a5a80e03bc3a1923301ee12bc188842706de21d443d8865114604742be88b50246044458e8087014a0acc59040f781ee03ba08ec1eb164503de7a59349110503d613e935681df03bc07a80f7003604a408e802115522a5c370813500960e6478c8a71276a4094075413580422aa498e8867121e21e447b81630caa181c2db81430ce2172c3e78527209e29c4554805b152d03de00d80210e86295207ac0ef0042501c04d87cf0286012c07a92d901d503d67488a9681e70dfc55440ef81de006c0798129023a008453080f500960e6478c8a7101d64c7407b88748253008452a411d804229ea07bc0d7084e09f49ab82e1193903d6010814301964de43e780eb07ca448c37640f380422984077801b004203cc5228015088648cc520826c81e7008407780f315560e6478c8021155229c4546842705a103ce077802127d62aa43c586071bea11e455040ef80424faca03809b14c21f3c3ed87d502c2050c98e804b10ea425410580dd018634f2075c021151903a6220839281c304848f5820681a3422c1b740cb8caa0116022931c818f161c2be8b5c815b181c36740ab883e0f4c1938458814b0f241cf4099883e0f4c81a4089883e4bc201dc7cf0155008601080c7014a031c010808901320054056803b067a0cdc0158041085e003c32882d5108a209c065880b246603a2065c33724660382063c0210112026400a83e9085e17b43288845104e092c40680c7019648841d640c7818e00841f4842f0112026400a8651104e203412585ed108a0cdc1d689e102520eca04cc0c70112008401d924d07da188c19e8337005609840f780988197022400a82290cda170c2d3877a815b0084217808901a2005432888270bda23cc91080cb014a203440783ad0159032e0109233244210bc04480d1002a194441383610bda23cc11a800f019611ac16a844901c2202c074d15119da1b92070c7f51afe206c50786f90bfe45748b140cb80424884217808901a20054328882706c217b44798235101a203c1d689e1026a032c684866d1e4609547c340d1804202249269221085e0f843118d7f07da0cf41b081ef018e0262065cf370cda3ce204cc623141e1b9404c81350252191440b87db120a0342063c021011228ac15640c597d2) (q (ReplayFast.packedGroup 6 0x2ec33a8b51121e505c43387cf06de181c8f78b39090e0aec5ac40218056008401d940702c2005c2f68023007e053c56d89cb179100fe00b802327da03dc05b403b8042005c2f6802f00460b02010c03b0056005c0118399007e0084013814e8043005c0118f4b212a243439b8091004100fe015801700460e640138737150900ee00b801b161e2b6c0d38a54805700ac5b38017007e0e64011803b0b0e00ac5948abd0c2613d201fc03f00b200ac01d86550b0e011459c403f805600ec00393ef002e04b44878867007e02145af802f0862049c12490fd16a2054c1f38e7d0fba3204207838f056211b201fcb3913de2d7a01dca61005700ec042802b007e005c7a59095121a111201fcaaf0076021400b83df007e016600b9143005d00fe34b802b010a110c00b8607054a06145468175005e087454b8e1d07b61c143f985fa8077017402c8be1029e195c00b803b007e0e640118adb0c26419402f403f802e161c32b803f0ce9017e9198bbc80bb016402e801727da005c3b080230c0e0e6202ec059002e0f7a02cca85004e0e6400b802314aa005c309804e807f243484a8cd1177a48cc01dc14f0cae05845e4841f00d900c621883dd038e0b7c1aa8061032e0eaa013c0170c0e013a010c0070096005c222401f90ce079a003c017002a001c0114017803e00ec013801702d201040108031105a05c41968127263232042118c670e5a0e5c15a80bb10f6219c476890f0a6618bc6a0805f0ce100c600f803b004e005c0b48041089e2fcc08d8d710fba320416e86370c760fac01f88af00620a0c0808d2f06b2088c0538e7501f60adc059403f802e00ec00f811b007e019416e802702d2010401081c105c63504025403f802e008454b403b802e008402c8d6900d201d403f84770fba32041f583850e5a448c0258655007601745d38313173d00ee01080591ad200ec23b87dd07d6448c3768017070a00fa03fd04f0e9a00c419a837a80eb01646b4801b0076009c00b8021157a2d7c39b83850afa00fc594406980b235a401d8027003e0104015865516be1cdc2be860708362ca202cc03b00ea007c00b80690082045c02c844f004201fc00d8c0515d215f42a780dd01b600fa03fc01f05d601a601380688077005c010803b0e6e35a43ee8c8100361cb409483eb070a448c025865505c203ca013c01f0042195c013807f011220b419693190fba320423b8c670e5a0fac2be8d53010202ec43d886702a223b448785370ce204e42e08f5c811301fc01380170cae007c0108bf300ca046c6b887dd190211dc61f86370c761cb41f580bb0102054460c844101120474314881d06563fec06e8541235e0e6430380e88113005c0138c4a8103053c056802a80ff009c00b8021043d01962c38017003e17d498c8bf0807f0b8c0254027804200fc2b980270afa019423b83eb1ad21f74891858880cb005c00f8021180a01262f6874b013623cc03f87d5018634ca013c03f0cda005c010803b045a11dc075838507d6012c04787e3004d00fe32b80170042012401f8d6908ee1cdc11687dd19020e141f580d70096019402e8e4d1ca61ec43d68e4b103a115c302812f0ce101963038657083500fe032801b003e00fc08b80590092195c21492c30172106c43a887b10ce181484a8865118a01d421e8321210e11645748081024501d600f801717e5019603f803e80b3007c5c1403f803e0124010814f007e02b41cc403f803e053c02c8049024a00fa02cc01f0bda2e0c07b8049802e008401d87371ad208b4538801b01d604a422083850096181c02c403f802e007c5f68a6b16ed009e22085e0802f005c0139319007e3a54064403f802e13fc0bd8016804f005c01f802107d235c464087dd263218ec23b804908f605447b580750c4620748d7868d12ba00fc00b8c81263200840138477009211ec7b587dd07d2054403a8623103a1a348d7842b088e11a41828065082a35c431d86370c72195c04480bb0d5224f40ba80dd01c1022609d8ba680eb01941ac8c8126323dac3ee83e9027a1ff4314868d102901260108017004e11dc00f8199029e13fc98c83e9027a09dc30283f6804f005c013802108ee11ec0bd40278042005c01f847726322aa432b801f0332053c27f847707d204f41a586050c5229bc1808a9e802f007c00b80270bda01a400d874315d1009e01d8017007e007c03480270082161c2c18105014a2fea013c03b009221ec432801700d21d0c00f8b8315d202e496e4017807e007c010803b002e17b41cc86070262007c367921f029d005e00b803b0406007c024923310ea42540628ae8802f10bc03a84470076195c00f802107da11a4182804910f6219c432890f0112161c5c182e3004e247405c8c0917fa037409182d501ae30142f48d1b04a609a473982e5002d02962b9857d1806003c3b890da80eb00ec00f814f00ea02242c38ae90c261b3a044c03f003e303a03ac03f00420d249264049803e0a5a01fc0d50092501c00d801f007601d400a8ae1007e03bc571857d022e181c20d8abe80eb1d0c0248069803e2ce2024c0d50091016632b8671145a243c0c280d88093501c00d801f15d2024401d801f085e120c0a7940701ee0d5c5bd403b803e0084542401f8092007c01d882d004201640e08007094a195454b86070bda01a461f403b803e) (ReplayFast.packedGroup 6 0x4e60bb817d16b504de2d0804e826b172409a84d10972387a09ace17098a4112005d265092645ac00541318c7639a2097c42305ad04b621c82aa8257197c91d41298d9605ba03fc065176205642d6931d10f221cc094807f173d04a6302926e80ff0f5c7ff400780fe0ce4003842b06d20ce41f48006824f390471d82751b31049643d8879114622cc09f407f809e03b401b923304a203b400b833f01d610a4070940705a201fa091c5930c9a101438f411f89aa36d40e18eb8823b332463d81b719c1046e212827d060e089c6c4829a823325ec00b41158aa6192a086c4fd0f65000e00184ba80a7000c029410b80060712083c00322cd041600193648203000c99c40ff800635d207dc003227903e60018d0481ef000c67a40f38006309a078c003159103be0018a8a81db000c53b40eb80062dc2074c003152503960018aa481c7000c41740e180062ee206dc00317cd03660018c2281ab000c60a40cf800630aa066c0031681032e0018b368193000c5a640c78006297a062c00315f902fe0018c3a816f000c61940b38006311a058c00316fd02be0018c00815b000c54140a780062b92052c00317dd025e0018af2812b000c58a409380062c1a048c00314d9023e0018b868113000c592408580062e8a040c003172501fe0018bd280eb000c5e2406d800631ba034c00318c901960018bae80c7000c62c406180062a7202fc003179d01760018b9a80b302ec08f40578c9e04aa01bc003006d01562b085e2809f000c02a40458006463c02a404197fa4de460f403f8a7e46b201dc0031b3a2e4a011c023006b000c681403180060252017c00326e100b60018b93063a2a4a011c003152629b41848a768043000c624401f8006303200ac003002900760018aac8037000c5ef4017800607e200ac227170d003e3e285bc800f000c74140059d46000e00e8215002e000c0179143002e000c01787370006049c01d8655002e00d4017801d08f600145af8a6116ce2d4424a812c800b000c093803b002e00d4017801d08f60014003803f152d001e0018127002e00d40868aaf06ca2aa2002c26b0061000e002801d0006005c08a400380062ce40018017000a00d457486130006007400b800500c603345c18429006a2ba40ad81b2800b001c0228004800f000c00e8017150a2fcc0868215167100160018a85181e161c00b800515d2006c309867709ea243c5c188f50732429c3e7911e800b005c01185ed002e000c01d8607118e243c433801d00462a146028d5317e60cc410a8b3926ee0102001c003003a005c002842f000e00d403180cd066e19449bb8827108a05b43e78613002e013c11381631dc5001e002842f003a005c007801f0732211400a940701620ce400380d7158e02840164015800a10bc001800f003e0e64254801508e21cb430980210005013e0498ac0805b05b4521802d0c6500862138761016e295405c814a801f0174002c003002e001401a800f0c26005c5808af5268a14aa007c613003a005c03180cd0c0e00d45808acd1626278c55e843d051e0b3c58b40058006184c0028017003e00ec1cc8b0114aa163c51f8acc800b000c3098005003e00ec58992d9157900160018005002e2c040868a54800b181c01d4003800a003c00b802100c60074328804f191621e443388b3118a243c339865300ae08ac27b852b02ea1f3c02c842f08e620ac9f7872d0ea2000c0724059919e2d4202bc14d1689013e0108005002e00d400e8abd01e20e9c5894005801e008432b8017006a042400e82cb084e06cc339815902be055448789970542219c98082a5000a0dba007c021002e018c328801d019a109c00f804f1916056443381b3118a243c339805713c62ca426d80f908c601645b3805f001e025a02fc3d50646117a02bc01700c603fc9f7404f802e00d4589804f13c62af2010c0170042017c00f803b07324c7443388c50a56015c57a405f8042114c00b801f00760e6402592d9263a219c48786730cae4fac55e8b2907aa28fa010c021003a005c00f839900be501c98e8867121e19cc33b86570a2a01842c3800f18da068c5b340618a2a00745558a610346003a02fc017152e2e5c966801d042a4b0202ec42f003a111c00b8023066211b2010c01b004101663b8827880af093400b810715190116987801c8083005c098818917d100fe00b8c3f183215f40c4403b802e008c01a83988057015c013c66503e2033c085922901c5007601381b5003a01041b0816d02ba00ea013c02700560074020836102da058c01dc0171da900ae00b85ed0045009e00e80410043005c031802100460e6400fc017003e4c72010c01700c6001c5878a5501de083200ec0170042018c3288515003a00d40ee8b39157a34ec645803b16c6219c05882850cc20bc44878b67001e063c91987f516b206a4651401d8042007400b803515b6053c031817f16ea10940ac861303650076010802b002e00d40ee801d004e005c0318651006a1454142866107660bc406e80ed023200949c192b9091a1dea013c017181212a4027401d802e00d400e802715d100ae00b80be804300840158b308077077400b8abd16722d4437189ca805700fc010802b002e298401d8abd01622ca48488b50807f005c011803b873200840158a61007617b45af403b8e9a195400b857d0492)))) (q (q (ReplayFast.packedGroup 6 0x26c0178344804f1dd4001822d009205b4027801d01ae009a011c05f0eea4ab400187a526ee1d1439c807d0e9a1d2c02783e5102a1f54017801d01ae006c4e480231cfe39c412f8e7880bf1dd495680030f4a4ddc3a6874b045a013c00940358eea4ab4001822d006a01b40244035806200d43ba92ad000608b4027805f00db0f9440e91fd0fb6030a02fc01d02da028c01b80871b5e36b426c8db0806f028c00e8da5012500d63ba92ad000608b40278031006a143c283801d006e122c457850d01ae006c1f2847500bb012471b4037a55a013c01880350a0e143c01b86c08093056c0b180a6806b4ab40278031006a00dea038048806b4ab4027801d0eea000c11680350fb622bc409881d01ae006c1d883e500a605b47218e55037638da01ac035099200c43df8775255a000c027904f1026505c03e8767068900d63ba92ad00061ce4099807d034900c601887db099100c63d187ab282e413c04d8ab7009e007400d80d70eda008c725401381ae007400d805302da38dc02e815d002500be3ed825680571c443fb876b04861c22013c01b1c6d005e21e87751aa6219c46280170c9e35c40558bfc800f035c752809101ca03a405682d9018d000e036800301de001c0298d6900a6501c0628027064217b4078402780a6501c0628097005e029a003c0ef00da009c003924f01de04240368027006e001c018802b022e027a018c42708460292015c0ef004e00dc01580d9017e02bc017c43904e100ae07780370056036c0528d5310ee04b2015c06d01de009c003802b066a00bc06a814301c2219c4628098805f0e5c43388c5025a0082015c06d01de009c0048007806e04240038031020e00b4015801501ae006c0179165167a47c497588628063001c01b8109085e211406b801b0062023c05883c907da120c0418e788063001c084831d00b9001e1828007006e00540158107005e017c05f810104e100be04080850202357200ac0af00be02c2003c0370036042406b842f0672001c4228e47005e0054724402f86ee4a3c0388030802b08f400a80da804f17b403680ef280e009c01b802b021200b4083802f01f2028422c402fa80e029406a8351020e0be42f6803a804f0424013402b805e109c052401b821200d2001c00301dd004e05283210161000e00d806d000606d401b816d00120c1401540038006006c00981b5006e0c140b6802b805601fc0ae83ef1d8101fe0528101050100ae0da80fe8027004c04480c9019a0f3c19080370342032a009c04f036a01b4015803700fe02cc02e809d0c5605b47a48ebf0c2a004a059c321004100b6193802c80bb035c725803581760174042401b809e039c03680030036413c3e78035016e02cc06540b7823203ba059d0b509ed00d6036801b209e1f3ca03800301de033406c80db13de056443c88f7257a00ac079401b80ca007c027806d280e017406b81b502b21472001c06d006a013c98780b3003a00dc08280cf0036007c001820506a20f2c92f40b382fa033a01ac04f019e01b401a811701ce007403f802101ce0f3c17780a1918a0236433829880ff01fc0584035888200d439b8037004603a41e78280806b110404680a5015a0f3c01a8280811b06d40b6817d0406057475c8d591d36006e00e80df00350016027800480eb04e40bb8c2080df193c02740618c9a14541ce405f803e02340848291005a00ec05e805f02c61094092820080bf02f4290829102120f1401b80d700be1094030803b005a01bc03a8163040238e443d8879114622cc1b183730f9e448c41b80b7090e399203ad1f7167a47c40b1812680df0424148802d017a0d3c05980a10e5e49fc740406187a6017e01b801e80bb02e406080e480b3167c3439154806b094418a80a4805703bc01a802b002d00d603480ef002e03b400f803501ee4b6429080ef0212035c0308053084e0e5c43d886510ea02ec02c805d076a034406e821500ea018c2cd825b1a9e267c73d405d884e08541828e1900e9016607780610af2085402c806f00ba0c2c02f40598a4203bc08480d700c2014c213839710f221cc43a80bb02b201d4224805901ba044c107817507ae072a03ac0d500ea020464e80f480b31484077806100b2014a041c3050622028407540598106016207bc03500420cfc004403580c2148402980ef042a4b6407b8453017604bc1828009006903be027801c81db013c073c037003902d6211801b003e0c5421d941e813f03ec074830f01d901869698061032a188c0f681e9008603f4081830d021e4c5c94f4061832a188c98b8d4118a6198c1e283e507d6027c2ea8ca3192217fc7f192d301ce156c0b9810b01d202b403080ed01de0c3c11e835102c602d408d80910982001205ac3ad016a441c07280c1090e02447f284c10699042e6298d41262e0f941f58195013e188c2ea8fe31922039c0b992d1086e328c2ff92d30ab60eb407d802104e205140858147047a09420a3cf391e6e133479a410b84e2042a0a2c27101b5050e6a980d8813f188c0ca92d3013e491434286390ab64f9204fd2d1080e188c9698803100e1fc46a09317032a314c04f84df27c9027e2b5855b0aca007400b87b50f7a027c1a240098e9a22bc82787d50012030c18f413f8b162bac56e413d880e356a09ac1350b923264708411d98fa047209dd23d009d) (q (ReplayFast.packedGroup 6 0x740038033804205b2018cc7d019100ae01580311d1206dc0e180351e1100c601580d51d1206e46de80311b7100a604d8028805701f40158ee9006a3bb2014c08900c2019c014880f016100a601b804f00c200a48d680c5013202cc039807880530224030802923a2016c01980cc800b0264002405b80a6056c03d4033816e022c019854d08fe016a066c06123a204ec0148089018302bc0324079809a14ec24b83830d4a00f2032c053003603346e5403780c2019405b803680cf016c2a180d2806f02642b340278c9624dc0138814805701f401b802b1dcd01962719161054e0bb405385e500cd018609d90e9002e17ac8b085e5129217dc1a980610006006c0324013818201e4009802b1e1d03567048e0700623832069c47f012e024a02cc7a100b1033676381c31eb10276047809f106e014429c80d30c961a940668149013a16f2068c6d3012a1242067c08f013e192c2f286a50921033602893d08197022c04a9278810f021c030804d092e1a9435081f70b790326047809f22c2154c01e407d80fa36b2063c13b22e9020600a8080806f00dc0188dac818b022c8d6402d9d963b140168ec28187047402940c19b7636dc01d8dbc812302640468090800b48ec002405b80b6001200fc01f000902fe930800480c30184002405980b2001205ec123000902ee0958004817304a400240b78262001202bc057000902d620080048167078400240b1956e0012019c033000902be6c98004815b382c00240ab9c420012053c90700090296931800481434324002409f8cf2001204ec61d0009026e30d80048133197400240978cbe001204ac5930009024e341800481231a04002408f8cf60012046c64f0009022e32680048113189c00240878e3e0012042c6250009020e2cf8004808b454c0024009801204fa00dc04500362aa2040c5b70c16099a00dc01b008a2aba03fcdc510223732002c003000900261ec80088093402c6fb8037201d0116022804918cd01f66d880311b5501ee7638ecb0056368a020c07d00f6010401d8e0c80fb40b47048013206d01ee702802b206101e678980411e2101c6408831880cb01946e5406f9eae3d540168f5a80db440440a401d803a0252034cf571eb200d46e24009827e2bac00440659efa004c7b2406380c6371c6e7802d1b91017e8ee805e80c7018c7b4802f1ee9018e01b80131ec5017e4a483be80bb155c08a405b8c4a499202ac47f1b4206aa027c6ff2789004e26b8012809315e400940458b0a004a020c4d1002500ee2678012806f132c0094035898a004a018c4c3002500be25f8012805b12f4009402b89ba004a014c1d700f5009e2f984e880471b4c08640218d9603b200fc67b0cf2464200ecd9300a5003e2b18055001d006e2bb8012802f142c09a8012802b121c009c063248e004c5848c5700c61b2c5fe8159084e182c3a48df510f621e43e788a3116638849318ab7186e2e7c39681408027004c0c580628027005461b804500c6189c5ac8aa10d0a018c009859f18b5004e03185930025005662b8063002a2d6494d86cb008100560d780628027005c628400789aa0bf408f4003800e1dd4956800280130f445f14007a55a48cc02780090e961d3439680070eea035c00e801b1cb6397c071806500d200844a9805b19bd002611680090026497412c8117002a00741e280b5004100560038009002622bc00a90490c76335c0148711209e17b403e881b24ba0964148822d0eea00040118629003e009c94f838722a1007e92e8163003d009e7668ecb1d9e1c8435f892f0cd5008e0b6804900d9002600480070676013c03785b1156e20a43da880d0045004e00a8009045a001c009940711e635540168409080e102c3da90c10b521694014801d006a3ecc0b68049006e021c6d14013a4660174414864f004e005401787db0052001c00987b5001208b4018803b068a00ac121855b037d00ee1f2803a80bb009c00a802f0fb600a400380130f6a00241168409080e10bc01a859f006100ee04583448063035c00e801b006100d60888344805f001c00987b50ae6035c0048305045a088455b8823003a006c31b863b00620f94891802e806305b402e402f803a006c50083e5102a50842b880dd024202344304027800e004c3da8009004e0884411840b1d4d009e003828d002600bc31b863b0c9e1cac20a8411051600c401a8801004e203c1dd83bd140201e44a48193199900d6009802f0c9e00c43518491003a006c06b8e5700c500c60038013195500be00382e71051004e00a80090e2e1c440149233002500563ea835d0c72208a009c8ab06890026116800726ee1edc00491f1002a00b40278012805b1c4438b8007013635543ea840b03fd005600387b70e221c5c3278ab710521f54405840b00521cac32086808027035c00e802d0025001e3ba92ad009e000c11680070f524ddc0178009002900be0038775255a000c04d8d55101a00bc011c80b0ffe102420385f8802b007401691f101ae004e00d8013002a39841f2803b07a639e2003c775255a000c9198775255a000c02f83e5004600c43df8035045a013c3b28345005e0ba4172809b104a102489f878703b6001a02fc0350eea4ab4001822d02da012402f8259209e17b4407806d80a63b041ec83d70149017e956802300621efc0278027280e) (ReplayFast.packedGroup 5 0x14c003855301061b6c00f4009800202240298009010a002c009800719c2003e047809f0136154c02e801f02924a14036400b810a022400780850002026c02f91dd0016252400a8f0b00763c3200ac085002e00ec7838f150736005461240179e26097c782400b80123bda000c005026e02240298009010a002c000806300de06e401691a90086006405c40018006026c09b804b0112014c00588050002176c7ab81b9002e3b12005c1370016002404280891dee3be401780a31b69002e00b801d0112021400480530016006c031880b009e070c6e885c71b8d007604280090016006c03186051eaa3d5c017807e80370224042800f826e028a005c089010a026c005813b1e0602ec23f400b8276002c0428089001e019400bc0890065003e0048059002d002e0048017101602c2004c00b010a026c044800f013a002400d809500a6256c003401b811e027c23f849709261a9429c803c8013003c047809f0016021404d8009089a084c4a5801b003a14e4013401d8aaa033a00dc08501a10026007808501a20224042800f026e027c00e800b013a00fc0ef801b0bce000c04d8009004236cc1098007027a02f40294021810a026c24b916b04622052004d09923ea49ec056840f027a36cc36f8a63068a0024024401d808e01aa007c01b010a179c0018089003a02dc007880b100a008c90a90e722fa01c4034804d01160024049854d0c7e1fac01c400f81120214007804700a202bc02d401d811204ec042800f008e0144060400f810a02bc249400b801e10340f880850136022400e847f001500762068413082e0ef440080be8037021404d80891292006c20b841318fa0ee4007401b81360214153801b001a4994043401b81360214153808b096a482435686a1014e02a42b1400f810a179c0448ceb081a105c1c4800300123402001c085013600ac00180ab054e022c84d916b2412004405391ff001d000e001813b00aa00dc01a80850042004a001c02b000604ec02a8037006a022404d801d010a01dc4a1907d02763a24030801a804304ec02a8037006a022400e8085015600844058041037206f40b68e891b5200ec6d8402b8276015401a802b00ce005a015c02b00cf202c055402b810a179c09d8055006e00d4044801d0056457c0b69125085635ca030c00d242a04ec05a80a70196368485885be80ab021404480a2806f022404280370276028a01bc089006a021404d80b7000600dc09d816d00ca022c0498097035a48c421680550142019c2a6404f9d863b140178da2806b10bc01a809b011211ac9188449035900de04d80891d2a100c0d64035826e022404280a30112))) (q (ReplayFast.packedGroup 3 0x21404780030112026c00080c7012a027c003800900ba1c0c25980570136021404f808f0006001c04a80890002031c004805d0b7a1acc3528083101e1d5c058400983ea07cc061907d0049001e0418553012a04dc008800d0e0612d432586a10d564e5c15f8756800704dc042800110220154031880f03be02c2000c0af011a004c00480010112014c00180850136011400780150016001a007c053026e012c02f855b23ea01d40408390800f01140098009000202240298007001e005668081bd18f5004e0428089000200c448d8028801300040448053010a026c0048945128641f408f400b8002021404d89450112) (q (ReplayFast.packedGroup 1 0x1c04180030ab2156c042809b1292023c09b8001101e092c055840708160c0a003c083012a000c000880f010a026c0038019096a02947b580b0800f) (ReplayFast.packedGroup 0 0x1220014000880f014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36578 : (runProg 6 (evenMask 217) (s36578,get4 s36578 0) p36578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h42 h63 h80 h103 h106 h124 h126 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3081 124),Z7606,(R u1 Z3 1)⟩,⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4538,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u29 Z1479 29),Z5620,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2240,Z6823,Z2240,Z2240⟩⟩,⟨⟨Z141,Z3460,(R Z7847 u128 128),Z141⟩,⟨(R u29 Z1057 29),Z4829,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5982,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6977,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z343,Z3729,Z343,Z343⟩,⟨Z1199,(R (R Z5011 u63 63) u127 127),Z1199,Z1199⟩,⟨Z1862,(R (R Z6306 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z7314,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z520,Z4078,Z520,Z520⟩,⟨Z1348,Z5439,Z1348,Z1348⟩,⟨Z2047,Z6602,Z2047,Z2047⟩,⟨Z2846,(R (R Z7465 u16 16) u80 80),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3204 126),Z7661,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4607,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),Z5674,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2277,(R Z6855 u128 128),Z2277,Z2277⟩⟩,⟨⟨(R Z191 u84 84),Z3530,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1119,(R (R Z4867 u63 63) u127 127),Z1119,Z1119⟩,⟨(R Z1788 u39 39),Z6050,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2506 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3794,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1215,Z5212,Z1215,Z1215⟩,⟨Z1924,Z6359,Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z555,Z4210,Z555,Z555⟩,⟨Z1381,Z5475,Z1381,Z1381⟩,⟨(R u103 Z2065 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2867,Z7489,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,Z7733,(R u65 Z62 65)⟩,⟨Z979,Z4734,Z979,Z979⟩,⟨(R u29 Z1565 29),Z5738,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2319 109),Z6911,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3613,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1143,Z4954,Z1143,Z1143⟩,⟨Z1823,Z6126,Z1823,Z1823⟩,⟨(R u49 Z2524 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3854,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1243,Z5253,Z1243,Z1243⟩,⟨Z1966,Z6434,Z1966,Z1966⟩,⟨(R u126 Z2769 126),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z575,Z4354,Z575,Z575⟩,⟨Z1411,Z5533,Z1411,Z1411⟩,⟨(R u42 Z2150 42),(R (R Z6780 u16 16) u80 80),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u49 Z2895 49),Z7524,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3393,(R Z7775 u128 128),(R u1 Z100 1)⟩,⟨(R u20 Z999 20),(R (R Z4783 u63 63) u127 127),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1632 u16 16),(R (R Z5806 u63 63) u127 127),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6947,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z314,Z3647,Z314,Z314⟩,⟨Z1179,Z4982,Z1179,Z1179⟩,⟨Z1840,(R (R Z6234 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z7213,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u42 (R u14 Z477 14) 42),Z4002,(R u42 (R u14 Z477 14) 42),(R u42 (R u14 Z477 14) 42)⟩,⟨Z1307,Z5299,Z1307,Z1307⟩,⟨(R u103 Z2016 103),Z6510,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R (R Z7443 u16 16) u80 80) u128 128),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z606,Z4430,Z606,Z606⟩,⟨Z1445,(R (R Z5583 u63 63) u127 127),Z1445,Z1445⟩,⟨Z2212,Z6799,Z2212,Z2212⟩,⟨(R u126 Z2990 126),Z7558,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3088 124),(R Z7622 u128 128),(R u1 Z15 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4553,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u42 Z2244 42),Z6831,(R u42 Z2244 42),(R u42 Z2244 42)⟩⟩,⟨⟨(R u20 Z161 20),Z3467,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1082 93),Z4840,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1735,Z5998,Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z6994,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z353,Z3741,Z353,Z353⟩,⟨Z1203,(R (R Z5020 u63 63) u127 127),Z1203,Z1203⟩,⟨Z1866,(R (R Z6322 u16 16) u80 80),Z1866,Z1866⟩,⟨Z2626,Z7344,Z2626,Z2626⟩⟩,⟨⟨Z536,Z4087,Z536,Z536⟩,⟨Z1354,Z5450,Z1354,Z1354⟩,⟨(R Z2051 u39 39),Z6630,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2850,(R (R Z7472 u16 16) u80 80),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7668,(R u65 Z34 65)⟩,⟨(R u20 Z896 20),(R (R Z4620 u63 63) u127 127),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5697 u63 63) u127 127),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u124 Z2288 124),Z6863,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3538,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,(R (R Z4875 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u103 Z1797 103),Z6066,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2510 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z385,Z3816,Z385,Z385⟩,⟨(R u20 Z1219 20),(R (R Z5221 u63 63) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1937,Z6378,Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z559,Z4240,Z559,Z559⟩,⟨Z1389,Z5495,Z1389,Z1389⟩,⟨Z2070,Z6754,Z2070,Z2070⟩,⟨Z2873,Z7495,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,Z7741,(R u65 Z66 65)⟩,⟨(R Z985 u84 84),Z4739,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1582 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2326 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z285,Z3617,Z285,Z285⟩,⟨Z1147,Z4961,Z1147,Z1147⟩,⟨Z1827,(R (R Z6174 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u49 Z2530 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1250 u84 84),Z5259,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1972,Z6454,Z1972,Z1972⟩,⟨Z2773,(R (R Z7427 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z585,(R (R Z4368 u63 63) u127 127),Z585,Z585⟩,⟨(R u20 Z1415 20),(R (R Z5541 u63 63) u127 127),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R u42 Z2157 42) u46 46),(R (R Z6784 u16 16) u80 80),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u113 Z2934 113),Z7529,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3399,Z7798,(R u1 Z104 1)⟩,⟨(R u20 Z1003 20),Z4804,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1654 u128 128),Z5853,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2441,Z6953,Z2441,Z2441⟩⟩,⟨⟨Z328,Z3672,Z328,Z328⟩,⟨Z1184,(R (R Z4990 u63 63) u127 127),Z1184,Z1184⟩,⟨Z1850,Z6250,Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z7259,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4016,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1323,Z5419,Z1323,Z1323⟩,⟨(R u103 Z2025 103),Z6534,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2819 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4467 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1452 124),(R (R Z5597 u63 63) u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2223,Z6807,Z2223,Z2223⟩,⟨(R (R Z3022 u60 60) u63 63),Z7571,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3098 124),Z7643,(R u65 Z21 65)⟩,⟨(R Z772 u80 80),Z4570,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),Z5653,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u42 Z2253 42),Z6839,(R u42 Z2253 42),(R u42 Z2253 42)⟩⟩,⟨⟨Z176,Z3496,Z176,Z176⟩,⟨Z1095,Z4850,Z1095,Z1095⟩,⟨(R Z1759 u106 106),Z6018,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2494 49),Z7011,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z359,Z3760,Z359,Z359⟩,⟨(R u20 Z1207 20),Z5043,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1870,(R (R Z6338 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u124 Z2659 124),Z7356,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z543,Z4104,Z543,Z543⟩,⟨Z1358,Z5458,Z1358,Z1358⟩,⟨(R u103 Z2057 103),Z6658,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2854,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3286 u60 60) u62 62) u63 63),Z7691,(R u1 Z38 1)⟩,⟨Z928,(R (R Z4692 u63 63) u127 127),Z928,Z928⟩,⟨(R u93 Z1531 93),Z5711,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2304 45),(R Z6868 u128 128),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3564,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,Z4922,Z1134,Z1134⟩,⟨(R u103 Z1809 103),Z6086,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2514 113),Z7084,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z392,Z3821,Z392,Z392⟩,⟨Z1229,(R (R Z5234 u63 63) u127 127),Z1229,Z1229⟩,⟨(R Z1946 u46 46),(R Z6398 u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2756 u62 62),(R (R Z7411 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z563,Z4314,Z563,Z563⟩,⟨Z1396,(R (R Z5505 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2076,Z6758,Z2076,Z2076⟩,⟨Z2882,Z7506,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3372,Z7748,(R u65 Z70 65)⟩,⟨(R u20 Z991 20),Z4745,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1604 u127 127),(R (R Z5760 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6937 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z294 u78 78),Z3632,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1155,Z4967,Z1155,Z1155⟩,⟨Z1831,Z6186,Z1831,Z1831⟩,⟨(R u113 Z2550 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨(R u29 Z1255 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6478,Z1976,Z1976⟩,⟨(R u126 Z2777 126),(R (R Z7432 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4408,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u20 Z1421 20),(R (R Z5550 u63 63) u127 127),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R u42 Z2162 42) u46 46),(R (R Z6790 u16 16) u80 80),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u42 Z2956 42),(R Z7538 u128 128),(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,Z7804,(R u65 Z118 65)⟩,⟨(R u20 Z1007 20),(R (R Z4812 u63 63) u127 127),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5919,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6959,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z332,Z3690,Z332,Z332⟩,⟨Z1191,Z4996,Z1191,Z1191⟩,⟨Z1854,Z6266,Z1854,Z1854⟩,⟨(R u49 Z2589 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4034,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1330,Z5426,Z1330,Z1330⟩,⟨(R u103 Z2029 103),Z6554,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2832 103),(R (R Z7453 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4494,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),Z5604,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2230,Z6811,Z2230,Z2230⟩,⟨(R u124 Z3028 124),Z7580,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3102 124),(R Z7651 u128 128),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4587 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2267 u60 60),(R Z6847 u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z185,Z3510,Z185,Z185⟩,⟨Z1114,Z4859,Z1114,Z1114⟩,⟨(R Z1763 u106 106),Z6038,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2498 49),(R Z7026 u128 128),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z366,Z3764,Z366,Z366⟩,⟨Z1211,Z5208,Z1211,Z1211⟩,⟨(R u109 Z1906 109),Z6350,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2668 124),(R (R Z7399 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z547,(R (R Z4119 u63 63) u127 127),Z547,Z547⟩,⟨Z1368,Z5464,Z1368,Z1368⟩,⟨(R u103 Z2061 103),Z6714,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2859,(R (R (R Z7485 u16 16) u80 80) u128 128),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3321,Z7712,(R u1 Z42 1)⟩,⟨(R Z933 u84 84),(R (R Z4717 u63 63) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1554 29),Z5719,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z6903,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3589,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1138,Z4928,Z1138,Z1138⟩,⟨Z1819,(R (R Z6110 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2518 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3842,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1236,(R (R Z5246 u63 63) u127 127),Z1236,Z1236⟩,⟨Z1951,Z6414,Z1951,Z1951⟩,⟨(R u126 Z2762 126),(R (R Z7416 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z568,Z4334,Z568,Z568⟩,⟨Z1407,Z5527,Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z6770,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2889,Z7516,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3382,(R Z7762 u128 128),(R u1 Z90 1)⟩,⟨(R u20 Z995 20),Z4771,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1627 u16 16),(R (R Z5782 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2395 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3641,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1170,Z4975,Z1170,Z1170⟩,⟨Z1835,Z6206,Z1835,Z1835⟩,⟨(R u113 Z2554 113),Z7204,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3990,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u93 Z1287 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2009 103),Z6498,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2787,(R (R Z7436 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z599,(R (R Z4420 u63 63) u127 127),Z599,Z599⟩,⟨(R u20 Z1430 20),Z5573,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2199,Z6794,Z2199,Z2199⟩,⟨(R u126 Z2979 126),(R Z7551 u128 128),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3454,Z7819,(R u65 Z128 65)⟩,⟨(R u20 Z1015 20),Z4822,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5966,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2466,Z6971,Z2466,Z2466⟩⟩,⟨⟨(R u103 Z336 103),Z3715,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1195,Z5003,Z1195,Z1195⟩,⟨Z1858,(R (R Z6294 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z515,(R (R Z4048 u63 63) u127 127),Z515,Z515⟩,⟨Z1341,Z5433,Z1341,Z1341⟩,⟨Z2043,Z6570,Z2043,Z2043⟩,⟨Z2842,(R (R (R Z7460 u16 16) u80 80) u128 128),Z2842,Z2842⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4514,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1473 29),Z5612,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,Z6819,Z2236,Z2236⟩,⟨(R u124 Z3035 124),Z7591,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3082 124),Z7607,(R u1 Z5 1)⟩,⟨Z724,(R (R Z4550 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1481 29),Z5621,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2241,(R Z6828 u128 128),Z2241,Z2241⟩⟩,⟨⟨(R u20 Z158 20),Z3462,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1070 93),Z4833,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5986,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6981 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u103 Z344 103),Z3733,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1200,Z5012,Z1200,Z1200⟩,⟨Z1863,(R (R Z6310 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2615 113),Z7316,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z522,Z4082,Z522,Z522⟩,⟨Z1349,(R (R Z5442 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2048,Z6606,Z2048,Z2048⟩,⟨Z2847,(R (R Z7466 u16 16) u80 80),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7662,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5675,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u124 Z2278 124),Z6856,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R Z192 u84 84),Z3531,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1120,Z4870,Z1120,Z1120⟩,⟨Z1789,Z6054,Z1789,Z1789⟩,⟨(R u113 Z2507 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3795,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1216,Z5213,Z1216,Z1216⟩,⟨Z1925,Z6362,Z1925,Z1925⟩,⟨(R u113 Z2708 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z556,Z4213,Z556,Z556⟩,⟨Z1382,Z5476,Z1382,Z1382⟩,⟨(R u103 Z2066 103),(R (R Z6749 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2869,Z7490,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3335,Z7734,(R u65 Z63 65)⟩,⟨Z980,Z4736,Z980,Z980⟩,⟨(R u29 Z1567 29),Z5739,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z270,Z3614,Z270,Z270⟩,⟨Z1144,Z4955,Z1144,Z1144⟩,⟨Z1824,Z6130,Z1824,Z1824⟩,⟨(R u49 Z2525 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z406,Z3855,Z406,Z406⟩,⟨Z1247,Z5254,Z1247,Z1247⟩,⟨Z1967,Z6442,Z1967,Z1967⟩,⟨Z2770,(R (R Z7423 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z579,Z4356,Z579,Z579⟩,⟨Z1412,Z5536,Z1412,Z1412⟩,⟨(R u42 Z2151 42),(R (R Z6781 u16 16) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2921 113),Z7525,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3394,(R Z7781 u128 128),(R u1 Z101 1)⟩,⟨(R u20 Z1000 20),Z4799,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1637,Z5807,Z1637,Z1637⟩,⟨(R u109 Z2421 109),Z6948,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3649,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1180,Z4985,Z1180,Z1180⟩,⟨Z1846,Z6238,Z1846,Z1846⟩,⟨Z2575,(R Z7214 u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4006,(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨Z1309,(R (R Z5302 u63 63) u127 127),Z1309,Z1309⟩,⟨(R u103 Z2021 103),Z6518,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7444 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z611,Z4448,Z611,Z611⟩,⟨(R u124 Z1446 124),Z5587,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2217,Z6800,Z2217,Z2217⟩,⟨Z2999,Z7567,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3092 124),Z7634,(R u1 Z18 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4556,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),Z5643,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u42 Z2246 42),Z6832,(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨Z163,Z3489,Z163,Z163⟩,⟨(R u93 Z1083 93),Z4844,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,Z6002,Z1750,Z1750⟩,⟨(R u49 Z2491 49),Z6996,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z354,Z3756,Z354,Z354⟩,⟨Z1204,Z5023,Z1204,Z1204⟩,⟨Z1867,(R (R Z6326 u16 16) u80 80),Z1867,Z1867⟩,⟨Z2628,Z7345,Z2628,Z2628⟩⟩,⟨⟨Z538,Z4088,Z538,Z538⟩,⟨Z1355,(R (R Z5453 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2052 u39 39),Z6638,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2851,(R (R (R Z7473 u16 16) u80 80) u128 128),Z2851,Z2851⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R Z3209 u125 125) 126),(R Z7672 u128 128),Z35⟩,⟨Z908,Z4676,Z908,Z908⟩,⟨(R u93 Z1527 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2290 u106 106),Z6864,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨(R u1 Z200 1),Z3542,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,(R (R Z4893 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u103 Z1798 103),Z6070,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2511 113),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z386,Z3817,Z386,Z386⟩,⟨(R u20 Z1220 20),Z5224,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1940,Z6386,Z1940,Z1940⟩,⟨(R Z2731 u125 125),(R (R Z7408 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z560,(R (R Z4250 u63 63) u127 127),Z560,Z560⟩,⟨Z1391,(R (R Z5498 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2072,Z6755,Z2072,Z2072⟩,⟨Z2876,(R Z7500 u128 128),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,Z7742,(R u65 Z67 65)⟩,⟨(R Z986 u84 84),Z4740,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6934 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z286,Z3618,Z286,Z286⟩,⟨Z1148,Z4962,Z1148,Z1148⟩,⟨Z1828,(R (R Z6175 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u49 Z2531 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1251,Z5262,Z1251,Z1251⟩,⟨Z1973,Z6458,Z1973,Z1973⟩,⟨(R u126 Z2774 126),(R (R Z7428 u16 16) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4378,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1416,Z5542,Z1416,Z1416⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z6785 u16 16) u80 80),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u113 Z2939 113),(R Z7530 u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3422,Z7799,(R u65 Z115 65)⟩,⟨(R u20 Z1004 20),Z4807,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5856 u63 63) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2443,Z6954,Z2443,Z2443⟩⟩,⟨⟨Z329,Z3674,Z329,Z329⟩,⟨Z1186,Z4991,Z1186,Z1186⟩,⟨Z1851,Z6254,Z1851,Z1851⟩,⟨(R u49 Z2579 49),Z7265,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4028,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1327,Z5420,Z1327,Z1327⟩,⟨(R u103 Z2026 103),Z6538,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2820,(R (R Z7450 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z615,(R (R Z4468 u63 63) u127 127),Z615,Z615⟩,⟨(R u124 Z1455 124),Z5598,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2224,Z6808,Z2224,Z2224⟩,⟨(R Z3023 u60 60),Z7572,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u124 Z3099 124) u128 128),Z7645,(R u65 Z22 65)⟩,⟨(R Z773 u80 80),Z4572,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1491 93),Z5654,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u42 Z2255 42),Z6840,(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨Z178,Z3500,Z178,Z178⟩,⟨Z1107,Z4854,Z1107,Z1107⟩,⟨(R Z1760 u106 106),Z6022,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2495 49),(R Z7015 u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z360,Z3761,Z360,Z360⟩,⟨(R u20 Z1208 20),(R (R Z5046 u63 63) u127 127),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1871,(R (R Z6342 u16 16) u80 80),Z1871,Z1871⟩,⟨Z2660,Z7371,Z2660,Z2660⟩⟩,⟨⟨Z544,Z4107,Z544,Z544⟩,⟨Z1359,Z5459,Z1359,Z1359⟩,⟨(R u103 Z2058 103),Z6666,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2856,(R (R Z7481 u16 16) u80 80),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,(R Z7696 u128 128),(R u1 Z39 1)⟩,⟨(R Z930 u84 84),(R (R Z4706 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5712,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2306 45),(R Z6873 u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z244,Z3566,Z244,Z244⟩,⟨Z1135,Z4924,Z1135,Z1135⟩,⟨(R u103 Z1810 103),Z6094,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2515 113),Z7085,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z395,Z3823,Z395,Z395⟩,⟨Z1230,Z5236,Z1230,Z1230⟩,⟨(R Z1948 u46 46),Z6402,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2757,(R (R Z7412 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z564,Z4317,Z564,Z564⟩,⟨Z1400,Z5516,Z1400,Z1400⟩,⟨Z2082,Z6761,Z2082,Z2082⟩,⟨Z2885,(R Z7511 u128 128),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3373,Z7749,(R u65 Z71 65)⟩,⟨(R u20 Z992 20),Z4747,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1606,Z5774,Z1606,Z1606⟩,⟨Z2382,(R (R Z6938 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R Z295 u78 78),Z3633,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1158,Z4968,Z1158,Z1158⟩,⟨Z1832,Z6190,Z1832,Z1832⟩,⟨(R u113 Z2551 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z459,Z3887,Z459,Z459⟩,⟨Z1278,Z5268,Z1278,Z1278⟩,⟨(R u103 Z2004 103),Z6482,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u126 Z2778 126),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z593,(R (R Z4417 u63 63) u127 127),Z593,Z593⟩,⟨(R u20 Z1424 20),Z5554,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2189,(R (R Z6791 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z2968 u60 60) u62 62),Z7546,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,Z7808,(R u65 Z125 65)⟩,⟨(R u20 Z1008 20),Z4815,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1659,Z5954,Z1659,Z1659⟩,⟨(R (R Z2458 u16 16) u46 46),Z6960,(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩⟩,⟨⟨(R u103 Z333 103),Z3691,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1192,Z4997,Z1192,Z1192⟩,⟨Z1855,Z6270,Z1855,Z1855⟩,⟨(R u49 Z2591 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4036,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1332,Z5427,Z1332,Z1332⟩,⟨Z2030,Z6558,Z2030,Z2030⟩,⟨(R Z2835 u127 127),(R (R Z7454 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4510 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2231,Z6812,Z2231,Z2231⟩,⟨(R u124 Z3029 124),Z7582,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u124 Z3103 124) u128 128),Z7654,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4588 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5663,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u124 Z2274 124),Z6848,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R Z188 u84 84),Z3512,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1116,Z4862,Z1116,Z1116⟩,⟨Z1765,(R (R Z6042 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2501 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z369,Z3767,Z369,Z369⟩,⟨(R u20 Z1212 20),Z5209,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6354,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2671 124),(R (R Z7400 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z548,(R (R Z4120 u63 63) u127 127),Z548,Z548⟩,⟨Z1369,Z5468,Z1369,Z1369⟩,⟨(R u103 Z2062 103),(R (R Z6716 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2860,(R (R Z7486 u16 16) u80 80),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R Z7717 u128 128),(R u1 Z43 1)⟩,⟨Z936,(R (R Z4718 u63 63) u127 127),Z936,Z936⟩,⟨(R u29 Z1555 29),Z5720,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z6906,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3591,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1139,Z4931,Z1139,Z1139⟩,⟨Z1820,Z6114,Z1820,Z1820⟩,⟨(R u113 Z2521 113),Z7180,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z402,Z3843,Z402,Z402⟩,⟨Z1237,Z5247,Z1237,Z1237⟩,⟨Z1957,Z6418,Z1957,Z1957⟩,⟨Z2763,(R (R Z7417 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z569,Z4336,Z569,Z569⟩,⟨Z1408,Z5528,Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z6771,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2890 u128 128),Z7519,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3384,Z7769,(R u1 Z91 1)⟩,⟨(R u20 Z996 20),Z4773,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1629 u16 16),(R (R Z5785 u63 63) u127 127),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2409 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3642,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1172,(R (R Z4978 u63 63) u127 127),Z1172,Z1172⟩,⟨Z1836,Z6210,Z1836,Z1836⟩,⟨(R u113 Z2555 113),Z7208,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z3992,(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨(R u93 Z1292 93),Z5279,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2010 103),Z6502,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7438 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z600,Z4422,Z600,Z600⟩,⟨Z1440,(R (R Z5576 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2209,Z6795,Z2209,Z2209⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7553,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3455,(R Z7822 u128 128),(R u65 Z129 65)⟩,⟨Z1042,(R (R Z4825 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,Z6974,Z2472,Z2472⟩⟩,⟨⟨Z340,Z3716,Z340,Z340⟩,⟨Z1196,Z5006,Z1196,Z1196⟩,⟨Z1859,(R (R Z6298 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z516,Z4064,Z516,Z516⟩,⟨Z1342,Z5434,Z1342,Z1342⟩,⟨Z2044,Z6574,Z2044,Z2044⟩,⟨Z2843,(R (R Z7461 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4518,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1474 29),Z5613,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2237,Z6820,Z2237,Z2237⟩,⟨Z3045,(R Z7596 u128 128),Z3045,Z3045⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3086 124),Z7612,(R u1 Z8 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z4551 u63 63) u127 127),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5624 u63 63) u127 127),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2242,Z6829,Z2242,Z2242⟩⟩,⟨⟨Z159,Z3463,Z159,Z159⟩,⟨(R u93 Z1076 93),(R (R Z4837 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6991 u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u103 Z346 103),Z3735,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1201,Z5015,Z1201,Z1201⟩,⟨Z1864,(R (R Z6314 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z7324,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z531,Z4083,Z531,Z531⟩,⟨Z1350,Z5443,Z1350,Z1350⟩,⟨Z2049,Z6622,Z2049,Z2049⟩,⟨Z2848,(R (R (R Z7467 u16 16) u80 80) u128 128),Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z7666 u128 128),(R u65 Z31 65)⟩,⟨Z883,(R (R Z4618 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1505 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 Z2285 124),Z6857,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R Z193 u84 84),Z3533,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1121,Z4871,Z1121,Z1121⟩,⟨(R Z1791 u39 39),Z6058,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2508 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z380,Z3799,Z380,Z380⟩,⟨Z1217,Z5217,Z1217,Z1217⟩,⟨Z1931,Z6366,Z1931,Z1931⟩,⟨(R u113 Z2714 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z557,Z4215,Z557,Z557⟩,⟨Z1383,Z5477,Z1383,Z1383⟩,⟨Z2068,Z6750,Z2068,Z2068⟩,⟨Z2870,Z7491,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,Z7735,(R u65 Z64 65)⟩,⟨(R Z983 u84 84),Z4737,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),Z6918,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z276,Z3615,Z276,Z276⟩,⟨Z1145,Z4957,Z1145,Z1145⟩,⟨Z1825,Z6146,Z1825,Z1825⟩,⟨(R u49 Z2526 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3856,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1248 u84 84),(R (R Z5257 u63 63) u127 127),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1969,(R Z6446 u128 128),Z1969,Z1969⟩,⟨(R u126 Z2771 126),(R (R Z7424 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z580,(R (R Z4366 u63 63) u127 127),Z580,Z580⟩,⟨Z1413,Z5537,Z1413,Z1413⟩,⟨(R u42 Z2152 42),(R (R Z6782 u16 16) u80 80),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2927 113),Z7526,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3395,(R Z7795 u128 128),(R u1 Z102 1)⟩,⟨(R u20 Z1001 20),Z4800,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1643,(R (R Z5810 u63 63) u127 127),Z1643,Z1643⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6949,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3651,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1181,Z4986,Z1181,Z1181⟩,⟨Z1847,Z6242,Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z7240,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z488,Z4010,Z488,Z488⟩,⟨Z1315,(R (R Z5306 u63 63) u127 127),Z1315,Z1315⟩,⟨(R u103 Z2022 103),Z6526,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2816 103),(R (R Z7445 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z612 u80 80),Z4450,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),Z5589,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2219,(R Z6805 u128 128),Z2219,Z2219⟩,⟨(R (R Z3020 u60 60) u63 63),Z7568,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3093 124),Z7636,(R u65 Z19 65)⟩,⟨Z767,Z4567,Z767,Z767⟩,⟨(R u93 Z1487 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,Z6833,Z2247,Z2247⟩⟩,⟨⟨Z172,Z3493,Z172,Z172⟩,⟨(R u93 Z1088 93),(R (R Z4848 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1751,Z6006,Z1751,Z1751⟩,⟨(R u49 Z2492 49),Z7002,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z356,Z3758,Z356,Z356⟩,⟨Z1205,Z5025,Z1205,Z1205⟩,⟨Z1868,(R (R Z6330 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u20 Z2647 20),Z7347,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z539,Z4100,Z539,Z539⟩,⟨Z1356,Z5454,Z1356,Z1356⟩,⟨(R Z2053 u39 39),Z6642,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2852,(R (R Z7475 u16 16) u80 80),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3284,Z7689,(R u1 Z36 1)⟩,⟨Z926,Z4680,Z926,Z926⟩,⟨(R u93 Z1528 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2302 45),Z6865,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3547,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1132,(R (R Z4897 u63 63) u127 127),Z1132,Z1132⟩,⟨Z1799,Z6074,Z1799,Z1799⟩,⟨(R u113 Z2512 113),Z7082,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z389,Z3818,Z389,Z389⟩,⟨Z1221,Z5226,Z1221,Z1221⟩,⟨Z1943,Z6390,Z1943,Z1943⟩,⟨Z2734,(R (R Z7409 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z561,(R (R Z4251 u63 63) u127 127),Z561,Z561⟩,⟨Z1394,Z5499,Z1394,Z1394⟩,⟨Z2073,Z6756,Z2073,Z2073⟩,⟨Z2878,Z7501,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,Z7743,(R u65 Z68 65)⟩,⟨Z988,Z4741,Z988,Z988⟩,⟨(R u93 Z1591 93),Z5755,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z289,Z3619,Z289,Z289⟩,⟨Z1151,(R (R Z4965 u63 63) u127 127),Z1151,Z1151⟩,⟨Z1829,Z6178,Z1829,Z1829⟩,⟨(R u49 Z2532 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1252 u84 84),Z5263,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z1974,Z6466,Z1974,Z1974⟩,⟨(R u126 Z2775 126),(R (R Z7429 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4386,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1418 20),Z5545,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z6786 u16 16) u80 80),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R Z2942 u125 125),Z7532,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3427,(R Z7802 u128 128),(R u65 Z116 65)⟩,⟨(R u20 Z1005 20),Z4808,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5859 u63 63) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2452,Z6955,Z2452,Z2452⟩⟩,⟨⟨(R u103 Z330 103),Z3675,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1187,Z4992,Z1187,Z1187⟩,⟨Z1852,Z6258,Z1852,Z1852⟩,⟨(R u49 Z2586 49),Z7266,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4030,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1328,Z5422,Z1328,Z1328⟩,⟨(R u103 Z2027 103),Z6542,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2823 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z616 u80 80),Z4469,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1458 124),Z5599,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2225,Z6809,Z2225,Z2225⟩,⟨(R (R Z3024 u60 60) u63 63),(R Z7577 u128 128),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u124 Z3100 124) u128 128),Z7646,(R u65 Z23 65)⟩,⟨(R Z774 u80 80),Z4575,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1493 93),Z5658,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u42 Z2257 42),Z6841,(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨Z180,Z3501,Z180,Z180⟩,⟨Z1108,Z4855,Z1108,Z1108⟩,⟨Z1761,(R Z6026 u128 128),Z1761,Z1761⟩,⟨(R u49 Z2496 49),Z7016,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z363,Z3762,Z363,Z363⟩,⟨Z1209,(R (R Z5050 u63 63) u127 127),Z1209,Z1209⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2662 124),Z7386,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z545,Z4108,Z545,Z545⟩,⟨Z1360,Z5460,Z1360,Z1360⟩,⟨(R u103 Z2059 103),Z6694,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2857,(R (R (R Z7482 u16 16) u80 80) u128 128),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,Z7705,(R u1 Z40 1)⟩,⟨(R Z931 u84 84),(R (R Z4707 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5713,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z6886 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩⟩,⟨⟨Z247,Z3572,Z247,Z247⟩,⟨Z1136,Z4925,Z1136,Z1136⟩,⟨Z1815,(R Z6098 u128 128),Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z7086,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z398,Z3829,Z398,Z398⟩,⟨Z1231,Z5238,Z1231,Z1231⟩,⟨(R Z1949 u46 46),Z6406,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2758 u62 62),(R (R Z7413 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z565,Z4326,Z565,Z565⟩,⟨Z1403,(R (R Z5520 u63 63) u127 127),Z1403,Z1403⟩,⟨Z2083,(R (R Z6764 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z2887 u128 128),Z7512,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z7751,Z88⟩,⟨(R u20 Z993 20),(R (R Z4750 u63 63) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1621,Z5775,Z1621,Z1621⟩,⟨(R u45 Z2383 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z296,Z3635,Z296,Z296⟩,⟨Z1167,Z4969,Z1167,Z1167⟩,⟨Z1833,Z6194,Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3888,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1281 93),Z5271,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2007 103),Z6486,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u126 Z2780 126),(R (R Z7434 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z594,(R (R Z4418 u63 63) u127 127),Z594,Z594⟩,⟨Z1425,Z5555,Z1425,Z1425⟩,⟨Z2197,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2197,Z2197⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7547,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,(R Z7811 u128 128),(R u65 Z126 65)⟩,⟨(R u20 Z1009 20),Z4817,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5958,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6963,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨Z334,Z3708,Z334,Z334⟩,⟨Z1193,(R (R Z5001 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1856,Z6278,Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z512,(R (R Z4046 u63 63) u127 127),Z512,Z512⟩,⟨Z1333,(R (R Z5430 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2041,Z6562,Z2041,Z2041⟩,⟨Z2840,(R (R Z7455 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4511 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z5608,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2232,(R Z6817 u128 128),Z2232,Z2232⟩,⟨(R u124 Z3033 124),(R Z7587 u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u124 Z3104 124) u128 128),(R Z7659 u128 128),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4600,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,Z5666,Z1500,Z1500⟩,⟨Z2275,Z6849,Z2275,Z2275⟩⟩,⟨⟨Z189,Z3527,Z189,Z189⟩,⟨Z1117,Z4863,Z1117,Z1117⟩,⟨(R Z1786 u39 39),(R (R Z6043 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2502 49),Z7045,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z372,Z3773,Z372,Z372⟩,⟨(R u20 Z1213 20),Z5210,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6355,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2677 u84 84),(R (R Z7401 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z550,Z4194,Z550,Z550⟩,⟨Z1370,Z5469,Z1370,Z1370⟩,⟨(R u103 Z2063 103),Z6719,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2864,(R (R (R Z7487 u16 16) u80 80) u128 128),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R Z7722 u128 128),(R u1 Z44 1)⟩,⟨(R u20 Z941 20),(R (R Z4719 u63 63) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1556 29),Z5721,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2317 109),Z6909,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z263,Z3593,Z263,Z263⟩,⟨Z1140,(R (R Z4936 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,⟨Z2522,(R (R Z7188 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z403 u80 80),Z3847,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1241,Z5248,Z1241,Z1241⟩,⟨Z1962,Z6422,Z1962,Z1962⟩,⟨Z2764,(R (R Z7419 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z573,Z4348,Z573,Z573⟩,⟨Z1409,(R (R Z5531 u63 63) u127 127),Z1409,Z1409⟩,⟨(R Z2133 u106 106),Z6773,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2891 u128 128),(R Z7521 u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3385,Z7770,(R u1 Z92 1)⟩,⟨(R u20 Z997 20),Z4775,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1630 u16 16),Z5802,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z300,Z3644,Z300,Z300⟩,⟨Z1175,Z4980,Z1175,Z1175⟩,⟨Z1837,Z6218,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z7210,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u42 Z475 42),Z3994,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u93 Z1293 93),Z5281,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2011 103),Z6506,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2810 u39 39),(R (R Z7441 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z601,Z4424,Z601,Z601⟩,⟨Z1442,Z5577,Z1442,Z1442⟩,⟨Z2210,Z6796,Z2210,Z2210⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7555,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,(R Z7826 u128 128),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z4827,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5974,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2482 u128 128),Z6975,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u103 Z341 103),Z3718,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1197,Z5007,Z1197,Z1197⟩,⟨Z1860,(R (R Z6302 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2612 113),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z518,Z4070,Z518,Z518⟩,⟨Z1344,Z5437,Z1344,Z1344⟩,⟨Z2045,Z6578,Z2045,Z2045⟩,⟨Z2844,(R (R Z7462 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4534,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1476 29),(R (R Z5616 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2238,Z6821,Z2238,Z2238⟩,⟨(R Z3051 u127 127),(R Z7604 u128 128),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3087 124),(R Z7617 u128 128),(R u1 Z12 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R (R Z4552 u63 63) u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),Z5639,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u42 Z2243 42),Z6830,(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨(R u20 Z160 20),Z3464,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1077 93),Z4838,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u42 Z1723 42),Z5994,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6992,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z347,Z3739,Z347,Z347⟩,⟨(R u20 Z1202 20),Z5016,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1865,(R (R Z6318 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2617 113),Z7326,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z533,Z4084,Z533,Z533⟩,⟨Z1353,Z5449,Z1353,Z1353⟩,⟨Z2050,(R Z6626 u128 128),Z2050,Z2050⟩,⟨Z2849,(R (R Z7468 u16 16) u80 80),Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7667,(R u65 Z32 65)⟩,⟨(R u20 Z894 20),(R (R Z4619 u63 63) u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5693,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u124 Z2287 124),(R Z6862 u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z194,Z3536,Z194,Z194⟩,⟨Z1122,Z4872,Z1122,Z1122⟩,⟨(R u103 Z1796 103),Z6062,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2509 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z383,Z3811,Z383,Z383⟩,⟨(R u20 Z1218 20),Z5218,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1936,Z6374,Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z558,Z4218,Z558,Z558⟩,⟨Z1388,(R (R Z5480 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2069,Z6753,Z2069,Z2069⟩,⟨Z2872,Z7494,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R Z7740 u128 128),(R u65 Z65 65)⟩,⟨(R Z984 u84 84),Z4738,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1581 93),Z5743,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z277,Z3616,Z277,Z277⟩,⟨Z1146,Z4960,Z1146,Z1146⟩,⟨Z1826,Z6154,Z1826,Z1826⟩,⟨(R u49 Z2528 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3857,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1249 u84 84),Z5258,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1971,Z6450,Z1971,Z1971⟩,⟨Z2772,(R (R Z7425 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z581,(R (R Z4367 u63 63) u127 127),Z581,Z581⟩,⟨Z1414,Z5538,Z1414,Z1414⟩,⟨(R u42 Z2156 42),(R (R Z6783 u16 16) u80 80),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2933 113),Z7527,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3397,Z7797,(R u1 Z103 1)⟩,⟨(R u20 Z1002 20),Z4802,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1653 u80 80),(R (R Z5813 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2435,Z6952,Z2435,Z2435⟩⟩,⟨⟨(R Z325 u39 39),Z3656,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1182,Z4987,Z1182,Z1182⟩,⟨Z1848,Z6246,Z1848,Z1848⟩,⟨(R u49 Z2577 49),Z7257,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z499,Z4012,Z499,Z499⟩,⟨Z1322,(R (R Z5309 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u103 Z2024 103),(R Z6530 u128 128),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2817,(R (R Z7446 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4466 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1451,Z5593,Z1451,Z1451⟩,⟨Z2220,Z6806,Z2220,Z2220⟩,⟨(R (R Z3021 u60 60) u63 63),Z7570,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3094 124),Z7637,(R u65 Z20 65)⟩,⟨(R Z771 u80 80),Z4568,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2249,(R Z6838 u128 128),Z2249,Z2249⟩⟩,⟨⟨Z174,Z3495,Z174,Z174⟩,⟨Z1091,Z4849,Z1091,Z1091⟩,⟨Z1754,Z6014,Z1754,Z1754⟩,⟨(R u49 Z2493 49),Z7010,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z357,Z3759,Z357,Z357⟩,⟨(R u20 Z1206 20),(R (R Z5028 u63 63) u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1869,(R (R Z6334 u16 16) u80 80),Z1869,Z1869⟩,⟨(R Z2649 u60 60),Z7354,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z542,Z4102,Z542,Z542⟩,⟨Z1357,Z5455,Z1357,Z1357⟩,⟨(R Z2055 u39 39),(R Z6651 u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2853,(R (R Z7477 u16 16) u80 80),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3285 u60 60) u62 62) u63 63),Z7690,(R u1 Z37 1)⟩,⟨Z927,(R (R Z4691 u63 63) u127 127),Z927,Z927⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5708,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2303 45),Z6866,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3553,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,(R (R Z4900 u63 63) u127 127),Z1133,Z1133⟩,⟨(R u103 Z1808 103),Z6078,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2513 113),Z7083,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z391,Z3820,Z391,Z391⟩,⟨Z1225,Z5231,Z1225,Z1225⟩,⟨(R Z1945 u46 46),Z6394,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2750,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z562,(R (R Z4252 u63 63) u127 127),Z562,Z562⟩,⟨Z1395,(R (R Z5502 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2075,Z6757,Z2075,Z2075⟩,⟨Z2879,Z7505,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R Z7747 u128 128),(R u65 Z69 65)⟩,⟨(R u20 Z990 20),Z4742,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1593 93),Z5757,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6936 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z292,Z3620,Z292,Z292⟩,⟨Z1154,Z4966,Z1154,Z1154⟩,⟨Z1830,Z6182,Z1830,Z1830⟩,⟨(R u113 Z2549 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1253 u84 84),Z5264,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z1975,Z6470,Z1975,Z1975⟩,⟨Z2776,(R (R Z7431 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R Z590 u16 16),Z4405,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1419,Z5546,Z1419,Z1419⟩,⟨(R (R u42 Z2161 42) u46 46),(R (R Z6787 u16 16) u80 80),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨Z2946,Z7533,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3430,Z7803,(R u65 Z117 65)⟩,⟨(R u20 Z1006 20),Z4809,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5865 u63 63) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2456 u46 46),Z6957,(R Z2456 u46 46),(R Z2456 u46 46)⟩⟩,⟨⟨Z331,Z3689,Z331,Z331⟩,⟨Z1190,Z4993,Z1190,Z1190⟩,⟨Z1853,Z6262,Z1853,Z1853⟩,⟨(R u49 Z2587 49),(R Z7277 u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z509 u106 106),Z4032,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1329,Z5425,Z1329,Z1329⟩,⟨(R u103 Z2028 103),Z6546,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2829 103),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z617 u80 80),Z4470,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1460 u84 84),Z5603,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2229,Z6810,Z2229,Z2229⟩,⟨(R Z3025 u63 63),Z7578,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u124 Z3101 124) u128 128),Z7647,(R u65 Z24 65)⟩,⟨Z776,Z4576,Z776,Z776⟩,⟨(R u93 Z1494 93),Z5659,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2260,Z6842,Z2260,Z2260⟩⟩,⟨⟨Z182,Z3506,Z182,Z182⟩,⟨Z1111,(R (R Z4858 u63 63) u127 127),Z1111,Z1111⟩,⟨(R Z1762 u106 106),Z6034,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2497 49),(R Z7021 u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z365,Z3763,Z365,Z365⟩,⟨Z1210,(R (R Z5053 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u109 Z1905 109),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2665 124),(R (R Z7398 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z546,(R (R Z4117 u63 63) u127 127),Z546,Z546⟩,⟨Z1362,(R (R Z5463 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u103 Z2060 103),(R Z6710 u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2858,(R (R Z7484 u16 16) u80 80),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,Z7706,(R u1 Z41 1)⟩,⟨(R Z932 u84 84),(R (R Z4708 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1553,(R (R Z5716 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u109 Z2313 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u14 Z255 14),Z3575,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1137,Z4927,Z1137,Z1137⟩,⟨Z1818,Z6106,Z1818,Z1818⟩,⟨(R u113 Z2517 113),Z7089,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3830,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1235,Z5242,Z1235,Z1235⟩,⟨(R Z1950 u46 46),Z6410,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2760 u62 62),(R (R Z7415 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z567,Z4332,Z567,Z567⟩,⟨Z1406,Z5521,Z1406,Z1406⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6769,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R Z2888 u128 128),Z7515,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R Z7753 u128 128),(R u1 Z89 1)⟩,⟨(R u20 Z994 20),Z4770,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1624,(R (R Z5778 u63 63) u127 127),Z1624,Z1624⟩,⟨(R u45 Z2386 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3639,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1169,Z4973,Z1169,Z1169⟩,⟨Z1834,Z6198,Z1834,Z1834⟩,⟨(R u113 Z2553 113),Z7203,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z3974,(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨(R u93 Z1286 93),Z5273,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2008 103),Z6494,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2783,(R (R Z7435 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z595,(R (R Z4419 u63 63) u127 127),Z595,Z595⟩,⟨(R u20 Z1427 20),(R (R Z5558 u63 63) u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2198,Z6793,Z2198,Z2198⟩,⟨(R u124 Z2976 124),Z7550,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,Z7818,(R u65 Z127 65)⟩,⟨(R u20 Z1012 20),Z4821,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5962,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2461 u16 16) u46 46),(R Z6970 u128 128),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨(R u103 Z335 103),Z3710,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1194,Z5002,Z1194,Z1194⟩,⟨Z1857,Z6286,Z1857,Z1857⟩,⟨(R u113 Z2603 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z513,(R (R Z4047 u63 63) u127 127),Z513,Z513⟩,⟨Z1335,Z5432,Z1335,Z1335⟩,⟨Z2042,(R Z6566 u128 128),Z2042,Z2042⟩,⟨Z2841,(R (R Z7459 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4512 u63 63) u127 127),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1472 29),Z5611,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,Z6818,Z2235,Z2235⟩,⟨(R u124 Z3034 124),Z7590,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 Z3202 126),Z7660,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5671 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2276 124),Z6850,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R Z190 u84 84),Z3528,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1118,Z4864,Z1118,Z1118⟩,⟨(R Z1787 u39 39),Z6046,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2505 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3793,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u20 Z1214 20),Z5211,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z1917 109),Z6358,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2681,(R (R Z7402 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z551,Z4204,Z551,Z551⟩,⟨Z1380,(R (R Z5472 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u103 Z2064 103),Z6724,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2866,(R (R (R Z7488 u16 16) u80 80) u128 128),Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R Z7731 u128 128),(R u1 Z45 1)⟩,⟨Z962,(R (R Z4720 u63 63) u127 127),Z962,Z962⟩,⟨(R u29 Z1564 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),Z6910,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u14 Z265 14),Z3595,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1142,Z4953,Z1142,Z1142⟩,⟨Z1822,Z6122,Z1822,Z1822⟩,⟨(R u49 Z2523 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3852,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1242,Z5249,Z1242,Z1242⟩,⟨Z1963,Z6426,Z1963,Z1963⟩,⟨(R u126 Z2768 126),(R (R Z7421 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z574,Z4350,Z574,Z574⟩,⟨Z1410,Z5532,Z1410,Z1410⟩,⟨(R u42 Z2145 42),(R (R Z6779 u16 16) u80 80),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z2892 u128 128),Z7522,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3392,Z7771,(R u1 Z99 1)⟩,⟨(R u20 Z998 20),Z4779,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1631 u16 16),Z5803,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u109 Z2412 109),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z308,Z3645,Z308,Z308⟩,⟨Z1177,Z4981,Z1177,Z1177⟩,⟨Z1838,Z6222,Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z7212,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3998,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1304,(R (R Z5284 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u103 Z2013 103),Z6507,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2811 u39 39) u63 63),(R (R Z7442 u16 16) u80 80),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨Z605,Z4426,Z605,Z605⟩,⟨(R u124 Z1443 124),(R (R Z5580 u63 63) u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2211,Z6797,Z2211,Z2211⟩,⟨(R u124 Z2987 124),(R Z7556 u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z139,Z3458,(R Z7831 u128 128),Z139⟩,⟨(R u29 Z1056 29),Z4828,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),Z6976,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u103 Z342 103),Z3719,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1198,Z5008,Z1198,Z1198⟩,⟨Z1861,(R (R Z6303 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2613 113),Z7310,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z519,Z4072,Z519,Z519⟩,⟨Z1347,Z5438,Z1347,Z1347⟩,⟨Z2046,Z6586,Z2046,Z2046⟩,⟨Z2845,(R (R Z7463 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4536,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1477 29),Z5619,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2239,Z6822,Z2239,Z2239⟩,⟨(R u124 Z3080 124),Z7605,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36578 ok36578)
