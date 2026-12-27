import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s20172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144024264971190312) (lf 57349) (lf 57349)) (node (lf 16308920467) (lf 138001058758712) (lf 16308920467) (lf 16308920467)) (lf 8523620447) (lf 3359023)) (node (node (lf 13422895238) (lf 95663954591790) (lf 13422895238) (lf 13422895238)) (node (lf 12416639157) (lf 891809492369981448) (lf 12416639157) (lf 12416639157)) (lf 62129454243881) (lf 3195253)) (node (node (lf 466965) (lf 109957605818432) (lf 466965) (lf 466965)) (node (lf 97926681079912863791333380) (lf 792724804888477732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129856946281) (lf 100066497396790)) (node (node (lf 3020251147) (lf 1130484879457419272) (lf 3020251147) (lf 3020251147)) (lf 1958031) (lf 2007225) (lf 95663149137936))) (node (node (node (lf 872488965) (lf 9297942734051098345516) (lf 872488965) (lf 872488965)) (node (lf 103916265447589) (lf 1130537659237564472) (lf 103916265447589) (lf 103916265447589)) (lf 1990891) (lf 3506497)) (node (node (lf 13758472325) (lf 1080959575597514798) (lf 13758472325) (lf 13758472325)) (node (lf 2056383) (lf 9076861008551869251592) (lf 2056383) (lf 2056383)) (lf 15906726091) (lf 3539325)) (node (node (lf 319523) (lf 131948912312384) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 1062946280223637542) (lf 15503909063) (lf 15503909063)) (lf 7986913395) (lf 109957605818435)) (node (node (lf 95119232770189) (lf 138000521592844) (lf 95119232770189) (lf 95119232770189)) (lf 7852433429) (lf 9335178535360133824700) (lf 109956800512016))) (node (node (node (lf 13221666949) (lf 1144008871808335916) (lf 13221666949) (lf 13221666949)) (node (lf 30239992635415) (lf 1130534364192292972) (lf 30239992635415) (lf 30239992635415)) (lf 15906709733) (lf 3457357)) (node (node (lf 149534722326536) (lf 918833285667848244) (lf 149534722326536) (lf 149534722326536)) (node (lf 16980091053) (lf 828759097989333006) (lf 16980091053) (lf 16980091053)) (lf 139104127639725) (lf 98966985670696)) (node (node (lf 1026915284114751620) (lf 1144024264971386952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532526851584983048) (lf 1062950678941237304) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 139104664576181) (lf 138551552344148)) (node (node (lf 61026049810471) (lf 1130512368053829652) (lf 61026049810471) (lf 61026049810471)) (lf 712789) (lf 3293443) (lf 1144052852273938448))) (node (node (node (lf 13355835527) (lf 9371909854331165917228) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 9076473698983914684424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7986864231) (lf 3178857)) (node (node (lf 3691175955) (lf 7527172402059630149686) (lf 3691175955) (lf 3691175955)) (node (lf 1441187619047702584) (lf 828759098391986196) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 69826572574823) (lf 94563637682220)) (node (node (lf 1035927981061849222) (lf 117654187327572) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 9003083065844430651448) (lf 1679437) (lf 1679437)) (lf 16577880247) (lf 95660598951952)) (node (node (lf 8781505959783715618958) (lf 138000521789476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 2056413) (lf 3391763) (lf 98962489376808)))) (node (node (node (node (lf 1138821) (lf 6443139112) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 138004548419692) (lf 31339638464533) (lf 31339638464533)) (lf 942181) (lf 3424565)) (node (node (lf 11476787339) (lf 900815588623450158) (lf 11476787339) (lf 11476787339)) (node (lf 499739) (lf 1098975075229401096) (lf 499739) (lf 499739)) (lf 108807456308923179341512744) (lf 3252619)) (node (node (lf 221195) (lf 112156629106752) (lf 221195) (lf 221195)) (node (lf 918844288368394372) (lf 1044931881579905060) (lf 918844288368394372) (lf 918844288368394372)) (lf 16175194349) (lf 10939433024)) (node (node (lf 15772000427) (lf 96766150270984) (lf 15772000427) (lf 15772000427)) (lf 130855441318030) (lf 1024123) (lf 98962489376784))) (node (node (node (lf 4630618117) (lf 810742496564248620) (lf 4630618117) (lf 4630618117)) (node (lf 103915996881045) (lf 1130533261996294212) (lf 103915996881045) (lf 103915996881045)) (lf 8929278100447367282850) (lf 3195205)) (node (node (lf 25839664226311) (lf 9372080992216517935150) (lf 25839664226311) (lf 25839664226311)) (node (lf 1126004373065187498) (lf 828759097855115276) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 9224444023324234301610) (lf 3473791)) (node (node (lf 1466531) (lf 1144052852273938496) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 7231952430489609371686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577880243) (lf 112156629106755)) (node (node (lf 130304007577765) (lf 1130493675953225742) (lf 130304007577765) (lf 130304007577765)) (lf 7986667591) (lf 14093884496544365527102) (lf 112156629106704))) (node (node (node (lf 2617319431) (lf 9371846803936382615596) (lf 2617319431) (lf 2617319431)) (node (lf 93694038668630720082395158) (lf 1130538762373087342) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16443613413) (lf 3391835)) (node (node (lf 10134659219) (lf 1135006070466052148) (lf 10134659219) (lf 10134659219)) (node (lf 4362592303) (lf 7231952417295469838350) (lf 4362592303) (lf 4362592303)) (lf 132507057627309) (lf 112161125400616)) (node (node (lf 30239724216359) (lf 112156629172300) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 891820490170613828) (lf 128106595147913) (lf 128106595147913)) (lf 139104664461493) (lf 117658683703382)) (node (node (lf 11142328850567594852366) (lf 1130537656821645332) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 6510256201) (lf 3514795) (lf 900814488306286632))) (node (node (node (lf 7305658333200028598407) (lf 9372080991117006307372) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653868811560468630) (lf 7305649318299359805448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040927463) (lf 3178861)) (node (node (lf 14429642899) (lf 9371846809433940754486) (lf 14429642899) (lf 14429642899)) (node (lf 175926223011896) (lf 7231952420594004721684) (lf 175926223011896) (lf 175926223011896)) (lf 16175194347) (lf 95668450885678)) (node (node (lf 57727112241189) (lf 131948912312404) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124496039062568972) (lf 9076861041537218084932) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16577781975) (lf 138546786926608)) (node (node (lf 131953275027628) (lf 1130538757407031332) (lf 131953275027628) (lf 131953275027628)) (lf 137453719142602) (lf 3326245) (lf 1135007169977434152)))) (node (node (node (node (lf 1138823) (lf 1144031961552699432) (lf 1138823) (lf 1138823)) (node (lf 93089501971846011145191444) (lf 135251742343195) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1892581) (lf 3391803)) (node (node (lf 42332338626571) (lf 7896125293534955274286) (lf 42332338626571) (lf 42332338626571)) (node (lf 352283) (lf 8560117987306438590472) (lf 352283) (lf 352283)) (lf 16175145191) (lf 3187075)) (node (node (lf 1810573) (lf 117653516222528) (lf 1810573) (lf 1810573)) (node (lf 1630279) (lf 7305739405685070168100) (lf 1630279) (lf 1630279)) (lf 16175194289) (lf 10939531328)) (node (node (lf 1417261) (lf 1130512367248523272) (lf 1417261) (lf 1417261)) (lf 16174915785) (lf 2056435) (lf 1135007169977434128))) (node (node (node (lf 9463472261) (lf 7379517379178834346028) (lf 9463472261) (lf 9463472261)) (node (lf 9002857885867424759956) (lf 1130531063107223622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7047258181) (lf 3162439)) (node (node (lf 1171595) (lf 963869282075672628) (lf 1171595) (lf 1171595)) (node (lf 8389140541) (lf 1071953477733564428) (lf 8389140541) (lf 8389140541)) (lf 68727060930637) (lf 10939269136)) (node (node (lf 55528894341157) (lf 1080973869248577608) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 9076626837863919976486) (lf 40136939708425) (lf 40136939708425)) (lf 68727329415253) (lf 117653516222531)) (node (node (lf 130303739076749) (lf 1130537656418992142) (lf 130303739076749) (lf 130303739076749)) (lf 135804116164759) (lf 1148555360443678910) (lf 131948912214032))) (node (node (node (lf 4764852231) (lf 9298077842039919706156) (lf 4764852231) (lf 4764852231)) (node (lf 105015777091751) (lf 792714907404632072) (lf 105015777091751) (lf 105015777091751)) (lf 16443547813) (lf 3473761)) (node (node (lf 945853788350218387) (lf 9371909858729212428340) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8523341871) (lf 792716007721582612) (lf 8523341871) (lf 8523341871)) (lf 139104127393965) (lf 10939531304)) (node (node (lf 88859811120682653817520134) (lf 963882476886474828) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044945627757707400) (lf 1062977067220303976) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826975162455) (lf 138549404860512)) (node (node (lf 131403519221927) (lf 1130504671606538262) (lf 131403519221927) (lf 131403519221927)) (lf 778333) (lf 3293449) (lf 1135001672419213352))) (node (node (node (lf 4899086345) (lf 819750793988456494) (lf 4899086345) (lf 4899086345)) (node (lf 3825655861) (lf 6789149491433807593480) (lf 3825655861) (lf 3825655861)) (lf 16577847527) (lf 3375473)) (node (node (lf 14429905047) (lf 100062001266742) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 9076861015148939018260) (lf 680003) (lf 680003)) (lf 140203773485231) (lf 107214061436974)) (node (node (lf 31338833158153) (lf 1144052852273938516) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758931085) (lf 9076897092324469669996) (lf 13758931085) (lf 13758931085)) (lf 9372058511608756486326) (lf 94564442800144)) (node (node (lf 1466419) (lf 1130504672680280102) (lf 1466419) (lf 1466419)) (lf 8389402717) (lf 3424553) (lf 131948912050216)))) (node (node (node (node (lf 1204363) (lf 1135039055815114792) (lf 1204363) (lf 1204363)) (node (lf 134702591025331) (lf 1130512370469748792) (lf 134702591025331) (lf 134702591025331)) (lf 1925351) (lf 3375425)) (node (node (lf 9887797105876965343236) (lf 963865983540953134) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1548459) (lf 7305793433487435923464) (lf 1548459) (lf 1548459)) (lf 16175145161) (lf 3416479)) (node (node (lf 1564815) (lf 139646433132608) (lf 1564815) (lf 1564815)) (node (lf 12027736550504384708614) (lf 828759099599945766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175177905) (lf 138549404860480)) (node (node (lf 11068532857727317475340) (lf 1130537656016338952) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14430134419) (lf 14020088513050138345532) (lf 6442975248))) (node (node (node (lf 10000375941) (lf 94563637657644) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 1130538759688732742) (lf 1499191) (lf 1499191)) (lf 7315693605) (lf 3293511)) (node (node (lf 1433743) (lf 1144013269854847028) (lf 1433743) (lf 1433743)) (node (lf 12685058221) (lf 9076861010750892507148) (lf 12685058221) (lf 12685058221)) (lf 68726792233005) (lf 6442999824)) (node (node (lf 99517413499013) (lf 9298122893429356281928) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028805) (lf 9076861025044543668262) (lf 7047028805) (lf 7047028805)) (lf 13724936101522781667380) (lf 13087014996)) (node (node (lf 8707709976289488486540) (lf 1130494775867523092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 135254360342678) (lf 17047716080) (lf 1144031961552699408))) (node (node (node (lf 10134560903) (lf 1080958476085788716) (lf 10134560903) (lf 10134560903)) (node (lf 135801968418967) (lf 9002677715489687502856) (lf 135801968418967) (lf 135801968418967)) (lf 7449944167) (lf 3162467)) (node (node (lf 12147925139) (lf 900819985864589366) (lf 12147925139) (lf 12147925139)) (node (lf 1564847) (lf 6789149498030877360148) (lf 1564847) (lf 1564847)) (lf 9298240007368015970476) (lf 131954482479144)) (node (node (lf 127005338427527) (lf 1135019264605683788) (lf 127005338427527) (lf 127005338427527)) (node (lf 13758980235) (lf 8560172056890246201400) (lf 13758980235) (lf 13758980235)) (lf 13798700558169410289718) (lf 139646433230915)) (node (node (lf 7010555477762724118670) (lf 1130533258909286422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 778267) (lf 3408145) (lf 95663954444328))) (node (node (node (lf 9195012228) (lf 9371765740242601426990) (lf 9195012228) (lf 9195012228)) (node (lf 35737953542185) (lf 9002758780282980319240) (lf 35737953542185) (lf 35737953542185)) (lf 16577781927) (lf 3482023)) (node (node (lf 3825393673) (lf 1135007169977778230) (lf 3825393673) (lf 3825393673)) (node (lf 1728707) (lf 7305658333195195957270) (lf 1728707) (lf 1728707)) (lf 16040911023) (lf 98966986031156)) (node (node (lf 10920724715757726105608) (lf 9372026971011221946454) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1663175) (lf 2023657) (lf 819750793317302288)) (node (node (lf 12148170899) (lf 1130534359494672422) (lf 12148170899) (lf 12148170899)) (lf 16980353229) (lf 3440941) (lf 963880277192015912))))) (node (node (node (node (node (lf 548871) (lf 112155823800360) (lf 548871) (lf 548871)) (node (lf 8929043885775664726162) (lf 138001864065092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8523604055) (lf 3408175)) (node (node (lf 13422895236) (lf 1080959575597252654) (lf 13422895236) (lf 13422895236)) (node (lf 12416630964) (lf 1044931879700856840) (lf 12416630964) (lf 12416630964)) (lf 62129453998121) (lf 3277173)) (node (node (lf 466953) (lf 1135017065582231616) (lf 466953) (lf 466953)) (node (lf 97926681115941660810297348) (lf 6789149506826970382372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1657386792662171752) (lf 100066497658934)) (node (node (lf 7181033515) (lf 1130485978969063432) (lf 7181033515) (lf 7181033515)) (lf 16040681671) (lf 16443580601) (lf 95663954444304))) (node (node (node (lf 4630585349) (lf 9371729710346070769708) (lf 4630585349) (lf 4630585349)) (node (lf 103916265447573) (lf 1130538758749208632) (lf 103916265447573) (lf 103916265447573)) (lf 1925283) (lf 3522881)) (node (node (lf 13758734477) (lf 1135002771931267118) (lf 13758734477) (lf 13758734477)) (node (lf 1466539) (lf 792723703766220812) (lf 1466539) (lf 1466539)) (lf 15906726059) (lf 3359103)) (node (node (lf 1351843) (lf 138546787385408) (lf 1351843) (lf 1351843)) (node (lf 14430036103) (lf 1071953479478394918) (lf 14430036103) (lf 14430036103)) (lf 16577896691) (lf 112155823800387)) (node (node (lf 130303739125925) (lf 828739301008433164) (lf 130303739125925) (lf 130303739125925)) (lf 64327135043605) (lf 2089087) (lf 963880277192015888))) (node (node (node (lf 13221798021) (lf 900814489111822380) (lf 13221798021) (lf 13221798021)) (node (lf 65424633258023) (lf 1130537662727225452) (lf 65424633258023) (lf 65424633258023)) (lf 16443580645) (lf 3490125)) (node (node (lf 1204243) (lf 7896125296833490157620) (lf 1204243) (lf 1204243)) (node (lf 2072765) (lf 891809492772634638) (lf 2072765) (lf 2072765)) (lf 130307900154029) (lf 100066497314856)) (node (node (lf 1026919682161262724) (lf 9298239987019668127816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512069) (lf 1071957878195994680) (lf 13490512069) (lf 13490512069)) (lf 16980549861) (lf 139648916504660)) (node (node (lf 61026049777679) (lf 1130531059751780372) (lf 61026049777679) (lf 61026049777679)) (lf 6510272585) (lf 3318163) (lf 783720896249823272))) (node (node (node (lf 11208417415) (lf 1080958476085887020) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 6125057697579801018376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449927751) (lf 3211625)) (node (node (lf 3691175943) (lf 900819986669961270) (lf 3691175943) (lf 3691175943)) (node (lf 1441187619047702584) (lf 891809493175287828) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 69826572574767) (lf 94568939520044)) (node (node (lf 8486322024707295297670) (lf 1080981565829988436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 9076870042139403075640) (lf 59928551661581) (lf 59928551661581)) (lf 17114783975) (lf 4295294992)) (node (node (lf 8781505959233624260750) (lf 1130504672546062372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1728715) (lf 3424537) (lf 100059853537320)))) (node (node (node (node (lf 1204357) (lf 131948912214056) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 130853695766555) (lf 64325255864357) (lf 64325255864357)) (lf 827459) (lf 3359031)) (node (node (lf 909820592747806859) (lf 7896107279136445759534) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 516147) (lf 1107982274484158472) (lf 516147) (lf 516147)) (lf 13282128667113555558440) (lf 3277175)) (node (node (lf 1220749) (lf 1080976068271767616) (lf 1220749) (lf 1220749)) (node (lf 8412634141899923931268) (lf 1071953479344177188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175194349) (lf 5637693504)) (node (node (lf 11745452171) (lf 138000521560072) (lf 11745452171) (lf 11745452171)) (lf 1679561) (lf 1040507) (lf 1080962874132037648))) (node (node (node (lf 2483200005) (lf 810742497369554988) (lf 2483200005) (lf 2483200005)) (node (lf 134702322458773) (lf 1130534361507938372) (lf 134702322458773) (lf 134702322458773)) (lf 1876069) (lf 3260741)) (node (node (lf 9961448974183116652550) (lf 819754094670823476) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1548349) (lf 882802293383659532) (lf 1548349) (lf 1548349)) (lf 1941613) (lf 3506559)) (node (node (lf 1351717) (lf 918844280784126024) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 7305739406784581795878) (lf 1646665) (lf 1646665)) (lf 16309182643) (lf 112163273048140)) (node (node (lf 130304007577741) (lf 1130494775464869902) (lf 130304007577741) (lf 130304007577741)) (lf 5839052823) (lf 17114783983) (lf 1144026463994478608))) (node (node (node (lf 4764803079) (lf 918828887621337132) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855654) (lf 792710509358055432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906676933) (lf 3318163)) (node (node (lf 12013707411) (lf 1144013269855010868) (lf 12013707411) (lf 12013707411)) (node (lf 8523358271) (lf 9002839848374808018958) (lf 8523358271) (lf 8523358271)) (lf 139104127590605) (lf 112163272884264)) (node (node (lf 30239724199943) (lf 1080976068271833164) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490495625) (lf 1044942877501489220) (lf 13490495625) (lf 13490495625)) (lf 1135041812513980596) (lf 131952334995552)) (node (node (lf 97318524510375) (lf 1130538756333289492) (lf 97318524510375) (lf 97318524510375)) (lf 794709) (lf 3547567) (lf 918828887084204072))) (node (node (node (lf 1122313) (lf 810743594733699118) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 9002749773083725561864) (lf 1515577) (lf 1515577)) (lf 16577798375) (lf 3162479)) (node (node (lf 118209782145171) (lf 918834385179476022) (lf 118209782145171) (lf 118209782145171)) (node (lf 565315) (lf 7305739396888977145876) (lf 565315) (lf 565315)) (lf 16175194343) (lf 918829992434565166)) (node (node (lf 31338833174537) (lf 138546787385428) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285601153036) (lf 9076861042636729712710) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16577781943) (lf 783720896249823248)) (node (node (lf 131953275027628) (lf 96768163627035) (lf 131953275027628) (lf 131953275027628)) (lf 1810525) (lf 3162407) (lf 109955995140136)))) (node (node (node (node (lf 1204359) (lf 131948912312360) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337364) (lf 135251742384246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1925349) (lf 3473723)) (node (node (lf 24740152582149) (lf 918829987938271278) (lf 24740152582149) (lf 24740152582149)) (node (lf 94905178124558540946620442) (lf 8781478916191355863048) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15638257865) (lf 3219847)) (node (node (lf 120958896734348) (lf 6443139136) (lf 120958896734348) (lf 120958896734348)) (node (lf 12027736550504451858498) (lf 9002839860469435924516) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16175194289) (lf 6442999872)) (node (node (lf 59926403915789) (lf 1130531058946473992) (lf 59926403915789) (lf 59926403915789)) (lf 16107798728) (lf 2056427) (lf 1144014369366392848))) (node (node (node (lf 10000343173) (lf 7896026213243641315372) (lf 10000343173) (lf 10000343173)) (node (lf 9002839869819446395028) (lf 1130533262130511942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7047258149) (lf 3211591)) (node (node (lf 11745222795) (lf 98962489475124) (lf 11745222795) (lf 11745222795)) (node (lf 4094074925) (lf 1098975075497836556) (lf 4094074925) (lf 4094074925)) (lf 68727060930605) (lf 112163272884240)) (node (node (lf 88255274378863047984037892) (lf 1135017065582329928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 7305793449980110340134) (lf 7047028807) (lf 7047028807)) (lf 68727329300565) (lf 117660831105108)) (node (node (lf 6936768500368374268044) (lf 1130538755930636302) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 135804116066455) (lf 2089213) (lf 138546787287056))) (node (node (node (lf 4764917767) (lf 9371864818334892130348) (lf 4764917767) (lf 4764917767)) (node (lf 101717107859607) (lf 6789068426640514777096) (lf 101717107859607) (lf 101717107859607)) (lf 15369543845) (lf 3490145)) (node (node (lf 1220629) (lf 1080962874132398132) (lf 1220629) (lf 1220629)) (node (lf 12819292335) (lf 6789140490831622602772) (lf 12819292335) (lf 12819292335)) (lf 9298240007368016167116) (lf 13087014952)) (node (node (lf 88859811120685952352403462) (lf 8855401037858544992332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1108015262517346412) (lf 1663051) (lf 1663051)) (lf 69826975031351) (lf 138546787385411)) (node (node (lf 105015240155279) (lf 1130511268676403222) (lf 105015240155279) (lf 105015240155279)) (lf 761931) (lf 3195149) (lf 95661806960680))) (node (node (node (lf 40134926016521) (lf 7379517380278345973806) (lf 40134926016521) (lf 40134926016521)) (node (lf 35737953558569) (lf 7231871349203642138632) (lf 35737953558569) (lf 35737953558569)) (lf 16040911047) (lf 3408241)) (node (node (lf 963870385950048390) (lf 1080963973643927606) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1614019) (lf 9076897043945958047764) (lf 1614019) (lf 1614019)) (lf 16040943791) (lf 1144009973803499566)) (node (node (lf 57728185999397) (lf 1080981565830070358) (lf 57728185999397) (lf 57728185999397)) (lf 15906480269) (lf 2023669) (lf 1135001672419213328)) (node (node (lf 3691421747) (lf 1130511269750145062) (lf 3691421747) (lf 3691421747)) (lf 6241820749) (lf 3457321) (lf 138546787123240)))) (node (node (node (node (lf 1335435) (lf 783720897457799212) (lf 1335435) (lf 1335435)) (node (lf 99517816152213) (lf 1130531062167699512) (lf 99517816152213) (lf 99517816152213)) (lf 1990887) (lf 3408193)) (node (node (lf 11610988683) (lf 95663954755630) (lf 11610988683) (lf 11610988683)) (node (lf 2056381) (lf 8560172030501967134728) (lf 2056381) (lf 2056381)) (lf 1080992019110461640) (lf 3441021)) (node (node (lf 12751913102) (lf 117654187327552) (lf 12751913102) (lf 12751913102)) (node (lf 14430052551) (lf 882802295128490022) (lf 14430052551) (lf 14430052551)) (lf 1974505) (lf 139648916504640)) (node (node (lf 11068532865973856059404) (lf 1130538755527983112) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1089988771729391762) (lf 114852565098911132447113276) (lf 131948912050192))) (node (node (node (lf 11074117765) (lf 94564442964012) (lf 11074117765) (lf 11074117765)) (node (lf 31339772698647) (lf 1130533264412213352) (lf 31339772698647) (lf 31339772698647)) (lf 7852564549) (lf 3342663)) (node (node (lf 9346855575561) (lf 900818887158333492) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548469) (lf 792723703900438542) (lf 1548469) (lf 1548469)) (lf 110016382146554406048989228) (lf 13087014928)) (node (node (lf 125906229502117) (lf 9371909869724328706120) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899512329) (lf 882806693846089784) (lf 4899512329) (lf 4899512329)) (lf 13724904574675183108148) (lf 131952334995540)) (node (node (lf 8707709974640019669132) (lf 138000521658388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 135254360244374) (lf 3187075) (lf 131948912312336))) (node (node (node (lf 11208302727) (lf 1144008871808499756) (lf 11208302727) (lf 11208302727)) (node (lf 105015642742935) (lf 9076464691784659927048) (lf 105015642742935) (lf 105015642742935)) (lf 7986815079) (lf 3195235)) (node (node (lf 12147925125) (lf 918834384642506806) (lf 12147925125) (lf 12147925125)) (node (lf 17114325167) (lf 7305658332095684329492) (lf 17114325167) (lf 17114325167)) (lf 9298240007367613317292) (lf 138549404860456)) (node (node (lf 819750800901554310) (lf 1144026463994642508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1925323) (lf 9002893914660080746552) (lf 1925323) (lf 1925323)) (lf 13798732086115580952630) (lf 139651063988320)) (node (node (lf 8781505959783715651750) (lf 1130537656955863062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 104576584825608356753915930) (lf 3457297) (lf 819754091852234792))) (node (node (node (lf 109960357789828) (lf 918829986595995694) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362543157) (lf 9076545756577952743432) (lf 4362543157) (lf 4362543157)) (lf 15503777959) (lf 3506545)) (node (node (lf 188425) (lf 1144014369366736950) (lf 188425) (lf 188425)) (node (lf 1613893) (lf 828759098526203926) (lf 1613893) (lf 1613893)) (lf 17114718383) (lf 98962489499700)) (node (node (lf 10920940896786378440712) (lf 1135039055815114848) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1958091) (lf 2023609) (lf 95661806960656)) (node (node (lf 16308936883) (lf 1130537658029604902) (lf 16308936883) (lf 16308936883)) (lf 1810637) (lf 3457325) (lf 109957605818408))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112156629106728) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 138001998282822) (lf 1482805) (lf 1482805)) (lf 193520556818524) (lf 3457327)) (node (node (lf 1006739467) (lf 1135002771931004974) (lf 1006739467) (lf 1006739467)) (node (lf 516157) (lf 1062946278210371592) (lf 516157) (lf 516157)) (lf 13282160193960349040712) (lf 3309941)) (node (node (lf 1261038683465875464) (lf 112155823800384) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 125907840311429) (lf 7305658340891777351716) (lf 125907840311429) (lf 125907840311429)) (lf 202317723713644) (lf 1080963977066709046)) (node (node (lf 11745468587) (lf 1130493675550572552) (lf 11745468587) (lf 11745468587)) (lf 13624729743) (lf 1908921) (lf 1135002771930857488))) (node (node (node (lf 1409392645) (lf 6715425585324827770924) (lf 1409392645) (lf 1409392645)) (node (lf 101716973625493) (lf 1130512371275055172) (lf 101716973625493) (lf 101716973625493)) (lf 1990851) (lf 3547567)) (node (node (lf 918828891447050372) (lf 1144009971320225838) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056371) (lf 792724803277864972) (lf 2056371) (lf 2056371)) (lf 16040943787) (lf 3383707)) (node (node (lf 1368227) (lf 139646433230912) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 1098975077242667046) (lf 15503777927) (lf 15503777927)) (lf 16443662547) (lf 112156629106723)) (node (node (lf 103915728511141) (lf 1130504670935449612) (lf 103915728511141) (lf 103915728511141)) (lf 102762974726246480931749908) (lf 14093884496544902529086) (lf 109957605818384))) (node (node (node (lf 7231862348606289805445) (lf 900814489917128748) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 65424633258007) (lf 1130538762238869612) (lf 65424633258007) (lf 65424633258007)) (lf 15638241477) (lf 3539277)) (node (node (lf 1543675923) (lf 918833286473154612) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1044931880103510030) (lf 1564735) (lf 1564735)) (lf 132507057823917) (lf 10939269160)) (node (node (lf 8412526040113556504708) (lf 9372081006510169096264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 1098979475960266808) (lf 128106595147973) (lf 128106595147973)) (lf 16980549813) (lf 139646433132611)) (node (node (lf 11142112669538808283150) (lf 1130533258775068692) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 794711) (lf 3350935) (lf 810742494416699432))) (node (node (node (lf 13355901063) (lf 1135001672419639340) (lf 13355901063) (lf 13355901063)) (node (lf 9076626847213796245654) (lf 792723703497785352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7986798663) (lf 3309929)) (node (node (lf 5838921751) (lf 900819987475267638) (lf 5838921751) (lf 5838921751)) (node (lf 175926223028284) (lf 1044931880506163220) (lf 175926223028284) (lf 175926223028284)) (lf 69826438324271) (lf 107213927219244)) (node (node (lf 31338833174565) (lf 1135024762163740756) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285601153092) (lf 9076897063737167347768) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 17114783959) (lf 5637472272)) (node (node (lf 132503030849709) (lf 1130512369127571492) (lf 132503030849709) (lf 132503030849709)) (lf 2056403) (lf 3195173) (lf 900819985864507432)))) (node (node (node (node (lf 1335429) (lf 138546787287080) (lf 1335429) (lf 1335429)) (node (lf 64325255864341) (lf 138004682637422) (lf 64325255864341) (lf 64325255864341)) (lf 942183) (lf 3424567)) (node (node (lf 1155085) (lf 900815589428756526) (lf 1155085) (lf 1155085)) (node (lf 516139) (lf 7231952413996934955016) (lf 516139) (lf 516139)) (lf 13282160193960348811304) (lf 3309943)) (node (node (lf 1810581) (lf 1135019264605519936) (lf 1810581) (lf 1810581)) (node (lf 1026930679425286276) (lf 1107982276363206692) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175194345) (lf 13086916672)) (node (node (lf 15772016811) (lf 1130504670667014152) (lf 15772016811) (lf 15772016811)) (lf 1974477) (lf 2072827) (lf 100059853537296))) (node (node (node (lf 4630683653) (lf 9297969755648862617644) (lf 4630683653) (lf 4630683653)) (node (lf 6936804533563976614036) (lf 1130537660042870852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315726437) (lf 3293509)) (node (node (lf 1215997189164187654) (lf 918833285130879028) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362575925) (lf 891809492638416908) (lf 4362575925) (lf 4362575925)) (lf 68727060930667) (lf 3539327)) (node (node (lf 29140078370853) (lf 963880277192114248) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528773) (lf 8781478932684030279718) (lf 4899528773) (lf 4899528773)) (lf 9224480056519836713138) (lf 1135019267223158860)) (node (node (lf 103915460010125) (lf 138000521609230) (lf 103915460010125) (lf 103915460010125)) (lf 7986667543) (lf 17114783935) (lf 117653516222480))) (node (node (node (lf 1543626759) (lf 7896125292435443646508) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123407855638) (lf 792711608869699592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906676901) (lf 3375457)) (node (node (lf 12013723795) (lf 963869282746941492) (lf 12013723795) (lf 12013723795)) (node (lf 4228309039) (lf 9076626824669780443150) (lf 4228309039) (lf 4228309039)) (lf 139104127590573) (lf 10939433000)) (node (node (lf 56628540203047) (lf 1135019264605585484) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595131529) (lf 1044943977013116998) (lf 128106595131529) (lf 128106595131529)) (lf 2023543) (lf 131954482479200)) (node (node (lf 105015240155303) (lf 1130493676490096662) (lf 105015240155303) (lf 105015240155303)) (lf 696393) (lf 3178761) (lf 963864884028997672))) (node (node (node (lf 1140924423) (lf 7896017207143898185774) (lf 1140924423) (lf 1140924423)) (node (lf 35737953558581) (lf 9076536749378697986056) (lf 35737953558581) (lf 35737953558581)) (lf 15638257863) (lf 3211631)) (node (node (lf 12282159239) (lf 918834385984782390) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 9002839851673342902292) (lf 581699) (lf 581699)) (lf 16175194287) (lf 95668451049518)) (node (node (lf 57728185999399) (lf 139646433230932) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285601103884) (lf 9076861061328427384936) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16577650871) (lf 819749693805658128)) (node (node (lf 16107577518) (lf 96768164323366) (lf 16107577518) (lf 16107577518)) (lf 6510321749) (lf 3211559) (lf 112155286831144)))) (node (node (node (node (lf 1335431) (lf 138546787385384) (lf 1335431) (lf 1335431)) (node (lf 101716973740197) (lf 138005219508342) (lf 101716973740197) (lf 101716973740197)) (lf 1876163) (lf 3522875)) (node (node (lf 42334217707533) (lf 9298077843139431333934) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564861) (lf 9002839845076273135624) (lf 1564861) (lf 1564861)) (lf 16175145189) (lf 3375485)) (node (node (lf 1237135) (lf 131948912214080) (lf 1237135) (lf 1237135)) (node (lf 12027736542807803314182) (lf 9076626836764408348708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1974509) (lf 13087014976)) (node (node (lf 11068316684945203691532) (lf 1130533257969762312) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 5704933395) (lf 14020088513050675347516) (lf 109955995140112))) (node (node (node (lf 11074084997) (lf 819749696624312364) (lf 11074084997) (lf 11074084997)) (node (lf 9002857884217955877012) (lf 1130534361642156102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7852630117) (lf 3227975)) (node (node (lf 11745222791) (lf 1080962874132135988) (lf 11745222791) (lf 11745222791)) (node (lf 8389107765) (lf 9002839847275296391180) (lf 8389107765) (lf 8389107765)) (lf 62129722466349) (lf 10939432976)) (node (node (lf 88255274414891845003001860) (lf 1144024264971288648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528713) (lf 9002902911963730853926) (lf 4899528713) (lf 4899528713)) (lf 68727329169461) (lf 10939531348)) (node (node (lf 8707709976289488486564) (lf 1130485979774369812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 135254360342726) (lf 2089201) (lf 139646433132560))) (node (node (node (lf 4765048839) (lf 963864884029325356) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669479) (lf 7231790284410349322248) (lf 135802102669479) (lf 135802102669479)) (lf 9003074085041038983332) (lf 3514795)) (node (node (lf 5704425491) (lf 1135006070466150452) (lf 5704425491) (lf 5704425491)) (node (lf 1564855) (lf 9002749779680795328532) (lf 1564855) (lf 1564855)) (lf 9298240007368016167084) (lf 131948911853603)) (node (node (lf 100617059360903) (lf 9371909871923351961676) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679563) (lf 1099009162774216814) (lf 1679563) (lf 1679563)) (lf 13798732086116386390102) (lf 138551552344160)) (node (node (lf 131403384971407) (lf 1130512368188047382) (lf 131403384971407) (lf 131403384971407)) (lf 761883) (lf 3244303) (lf 900815587817930792))) (node (node (node (lf 4899282953) (lf 7896026214343152943150) (lf 4899282953) (lf 4899282953)) (node (lf 4362543159) (lf 7305658325498614562824) (lf 4362543159) (lf 4362543159)) (lf 16040911015) (lf 3441009)) (node (node (lf 1543675913) (lf 8855401025763917086774) (lf 1543675913) (lf 1543675913)) (node (lf 1630403) (lf 792724803948953622) (lf 1630403) (lf 1630403)) (lf 17114718439) (lf 98966985932852)) (node (node (lf 57727112224777) (lf 1135024762163822678) (lf 57727112224777) (lf 57727112224777)) (lf 130305886822541) (lf 16577896681) (lf 1144008871808172048)) (node (node (lf 3691405331) (lf 1130512369261789222) (lf 3691405331) (lf 3691405331)) (lf 8389369941) (lf 3375405) (lf 918844280247222312)))) (node (node (node (node (lf 7158066364012550996100) (lf 783720898799976492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573477) (lf 1130533261190987832) (lf 134702322573477) (lf 134702322573477)) (lf 1892547) (lf 3440961)) (node (node (lf 13758472331) (lf 963865984212058158) (lf 13758472331) (lf 13758472331)) (node (lf 1564851) (lf 8560181037701221892104) (lf 1564851) (lf 1564851)) (lf 7449976939) (lf 3473789)) (node (node (lf 1335331) (lf 1080981565829988416) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 891809494383247398) (lf 127008023060679) (lf 127008023060679)) (lf 16175145137) (lf 109956800512035)) (node (node (lf 11068532865973856010252) (lf 1130484879725854732) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 7852433477) (lf 16980549869) (lf 138546787123216))) (node (node (node (lf 13221601413) (lf 1080958476085624876) (lf 13221601413) (lf 13221601413)) (node (lf 65424767508519) (lf 1130537662458789992) (lf 65424767508519) (lf 65424767508519)) (lf 7852564517) (lf 3457353)) (node (node (lf 149534722342924) (lf 7896107282434980642868) (lf 149534722342924) (lf 149534722342924)) (node (lf 16980091061) (lf 792724803412082702) (lf 16980091061) (lf 16980091061)) (lf 132507057873069) (lf 94568939094056)) (node (node (lf 125906229436549) (lf 1080973869248675912) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 891813893100847160) (lf 57729259970569) (lf 57729259970569)) (lf 13724936101521842143284) (lf 131948912214083)) (node (node (lf 8707709976289488437388) (lf 1130504671472320532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1108003719927611542) (lf 3195139) (lf 138546787385360))) (node (node (node (lf 13355786375) (lf 963864884700430380) (lf 13355786375) (lf 13355786375)) (node (lf 135801968320663) (lf 792716006916276232) (lf 135801968320663) (lf 135801968320663)) (lf 7047274567) (lf 3260771)) (node (node (lf 98966046916740) (lf 100062001102902) (lf 98966046916740) (lf 98966046916740)) (node (lf 2089151) (lf 9002758786880050085908) (lf 2089151) (lf 2089151)) (lf 1957999) (lf 138551552344104)) (node (node (lf 1035927981531652258) (lf 9372026965513663807564) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663115) (lf 8560181064089500958776) (lf 1663115) (lf 1663115)) (lf 17114783987) (lf 1144046257687216240)) (node (node (lf 8781442908838841073806) (lf 1130494776941264932) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1810643) (lf 3490065) (lf 900818886352863272))) (node (node (node (lf 109960357789828) (lf 95663149285422) (lf 109960357789828) (lf 109960357789828)) (node (lf 3825639465) (lf 828759097586679816) (lf 3825639465) (lf 3825639465)) (lf 9076870068535266164902) (lf 3539313)) (node (node (lf 466967) (lf 9372080996614564446262) (lf 466967) (lf 466967)) (node (lf 46734412161093) (lf 1107982275423682582) (lf 46734412161093) (lf 46734412161093)) (lf 9372026984762366017710) (lf 107214464090164)) (node (node (lf 1400875) (lf 1144052852273938528) (lf 1400875) (lf 1400875)) (lf 1958087) (lf 16577798329) (lf 900815587817930768)) (node (node (lf 12282388627) (lf 101166881374235) (lf 12282388627) (lf 12282388627)) (lf 2072797) (lf 3506477) (lf 1080973869248479272))))) (node (node (node (node (node (lf 1106053) (lf 117653516222504) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 138004279984232) (lf 64324987412517) (lf 64324987412517)) (lf 843877) (lf 3391797)) (node (node (lf 11476770955) (lf 1144009971319963694) (lf 11476770955) (lf 11476770955)) (node (lf 499755) (lf 1071953477465128968) (lf 499755) (lf 499755)) (lf 13282160193960349040680) (lf 3211639)) (node (node (lf 221203) (lf 963882476215304256) (lf 221203) (lf 221203)) (node (lf 1026932878649893058) (lf 828759099465728036) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 202317723697256) (lf 112161125400640)) (node (node (lf 11611234443) (lf 1130494775062216712) (lf 11611234443) (lf 11611234443)) (lf 16040648847) (lf 135256306679992) (lf 1144009971319816208))) (node (node (node (lf 2483134469) (lf 810742495222071340) (lf 2483134469) (lf 2483134469)) (node (lf 134702591025317) (lf 1130531062973005892) (lf 134702591025317) (lf 134702591025317)) (lf 1990819) (lf 3178821)) (node (node (lf 1171471) (lf 9298239972726016966702) (lf 1171471) (lf 1171471)) (node (lf 2056363) (lf 6789149493632830849036) (lf 2056363) (lf 2056363)) (lf 15772246187) (lf 3441023)) (node (node (lf 1400995) (lf 1135039055815114816) (lf 1400995) (lf 1400995)) (node (lf 127008023044231) (lf 1107982276497424422) (lf 127008023044231) (lf 127008023044231)) (lf 16443662515) (lf 112161125564492)) (node (node (lf 97318390243469) (lf 1130512367516958732) (lf 97318390243469) (lf 97318390243469)) (lf 1761367) (lf 14093884496544902398014) (lf 112155823800336))) (node (node (node (lf 1006706695) (lf 9298059827641410191404) (lf 1006706695) (lf 1006706695)) (node (lf 65424633159703) (lf 1130537662861443182) (lf 65424633159703) (lf 65424633159703)) (lf 15638241445) (lf 3391829)) (node (node (lf 82814444134824463330082835) (lf 98962489638964) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362592311) (lf 1062946278613024782) (lf 4362592311) (lf 4362592311)) (lf 139104396091565) (lf 109955995164712)) (node (node (lf 1368103) (lf 963882476215369804) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 1107986675215024184) (lf 13490512009) (lf 13490512009)) (lf 16443547829) (lf 139651063988308)) (node (node (lf 11142328850567594852390) (lf 1130534358286712852) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 712777) (lf 3482023) (lf 94562295316520))) (node (node (node (lf 13356032135) (lf 1144008871808598060) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 6789140484234552836104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6912794663) (lf 3342697)) (node (node (lf 12282159251) (lf 8855337975369133785142) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028280) (lf 1107982275289464852) (lf 175926223028280) (lf 175926223028280)) (lf 13503521126143666995246) (lf 819750800632234030)) (node (node (lf 22542605918217) (lf 1144031961552699476) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052438445024641036) (lf 8560181070686570725444) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 17114783927) (lf 6442778640)) (node (node (lf 11879694508) (lf 1130537657895387172) (lf 11879694508) (lf 11879694508)) (lf 2056395) (lf 3309861) (lf 100062001020968)))) (node (node (node (node (lf 1597573) (lf 139646433132584) (lf 1597573) (lf 1597573)) (node (lf 64324987297813) (lf 138005085290612) (lf 64324987297813) (lf 64324987297813)) (lf 106994141370981130044981282) (lf 3359035)) (node (node (lf 24740152582155) (lf 918829987132964910) (lf 24740152582155) (lf 24740152582155)) (node (lf 417835) (lf 7305739390291907379208) (lf 417835) (lf 417835)) (lf 13282160193960214593576) (lf 3449251)) (node (node (lf 1548429) (lf 1144026463994478656) (lf 1548429) (lf 1548429)) (node (lf 1026932878448541828) (lf 7231952429390097743908) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1974511) (lf 6442975267)) (node (node (lf 8633859947400709554314) (lf 1130511267736879112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1974473) (lf 2089211) (lf 100062001020944))) (node (node (node (lf 4630814725) (lf 819749694476828716) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424759972) (lf 1130538759554515012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7852597349) (lf 3342661)) (node (node (lf 11745222795) (lf 98961684168756) (lf 11745222795) (lf 11745222795)) (node (lf 4362575917) (lf 1044931879969292300) (lf 4362575917) (lf 4362575917)) (lf 62129722712109) (lf 112161125400643)) (node (node (lf 29140078338053) (lf 109957605916744) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259987013) (lf 9002839861568947552294) (lf 57729259987013) (lf 57729259987013)) (lf 2007157) (lf 1144026466477916236)) (node (node (lf 130304812884133) (lf 1130512367651176462) (lf 130304812884133) (lf 130304812884133)) (lf 118211661586583) (lf 17114718399) (lf 6443139088))) (node (node (node (lf 2617368583) (lf 918828888426643500) (lf 2617368583) (lf 2617368583)) (node (lf 101717107957927) (lf 6124985639985762959368) (lf 101717107957927) (lf 101717107957927)) (lf 16443547845) (lf 3408225)) (node (node (lf 14161207443) (lf 8855401024664405458996) (lf 14161207443) (lf 14161207443)) (node (lf 8523341879) (lf 9076861011850404134926) (lf 8523341879) (lf 8523341879)) (lf 130307497500845) (lf 13086916648)) (node (node (lf 88859811084653856798556166) (lf 1144026463994544204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012041) (lf 1062958375522631750) (lf 15638012041) (lf 15638012041)) (lf 69826975260759) (lf 138546787385379)) (node (node (lf 97318524477583) (lf 138000521674774) (lf 97318524477583) (lf 97318524477583)) (lf 794697) (lf 3211529) (lf 94564442800168))) (node (node (node (lf 2751602697) (lf 810743596881182766) (lf 2751602697) (lf 2751602697)) (node (lf 31339772813353) (lf 792724803009429512) (lf 31339772813353) (lf 31339772813353)) (lf 15638257831) (lf 3285391)) (node (node (lf 14429642887) (lf 9371864823832450269238) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 9076626827968315326484) (lf 614467) (lf 614467)) (lf 17114718443) (lf 95668451147822)) (node (node (lf 57727112241161) (lf 1144046255204073556) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480325) (lf 9076870070726705397868) (lf 15906480325) (lf 15906480325)) (lf 140204310192311) (lf 94563637493776)) (node (node (lf 16107577516) (lf 138000521805862) (lf 16107577516) (lf 16107577516)) (lf 6510321741) (lf 3326247) (lf 6442975272)))) (node (node (node (node (lf 1597575) (lf 139646433230888) (lf 1597575) (lf 1597575)) (node (lf 101716973740181) (lf 1130511270958104632) (lf 101716973740181) (lf 101716973740181)) (lf 1876131) (lf 3350935)) (node (node (lf 9887652990688889487364) (lf 9371864819434403758126) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1548467) (lf 9076626821371245559816) (lf 1548467) (lf 1548467)) (lf 15638241481) (lf 3391869)) (node (node (lf 1564823) (lf 138546787287104) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 9076861023945032040484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177905) (lf 131952334995520)) (node (node (lf 11068532865973856059428) (lf 1130534357481406472) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 16309215443) (lf 14020088513050675216444) (lf 5637668880))) (node (node (node (lf 13221568645) (lf 9297978762848117375020) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424645268) (lf 1130537660177088582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7315693637) (lf 3260743)) (node (node (lf 1171591) (lf 1135006070465888308) (lf 1171591) (lf 1171591)) (node (lf 8389107757) (lf 9076626823570268815372) (lf 8389107757) (lf 8389107757)) (lf 68726792429645) (lf 10939531280)) (node (node (lf 88255274414894044026257412) (lf 963880277863219272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 9076689888258703278118) (lf 57729259986953) (lf 57729259986953)) (lf 13724936101522781798452) (lf 6443139139)) (node (node (lf 8707655931444491223180) (lf 1130493676355878932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 118211594469526) (lf 2072817) (lf 117654187327504))) (node (node (node (lf 9597689991) (lf 94564443127852) (lf 9597689991) (lf 9597689991)) (node (lf 100617327796375) (lf 7305577260705321746440) (lf 100617327796375) (lf 100617327796375)) (lf 1892455) (lf 3539297)) (node (node (lf 5704687637) (lf 1144013269855109172) (lf 5704687637) (lf 5704687637)) (node (lf 17114325175) (lf 792724803814735892) (lf 17114325175) (lf 17114325175)) (lf 8855504637150434525356) (lf 131948912074792)) (node (node (lf 127005875364007) (lf 1080976068271931468) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 7305793459875714990136) (lf 15772262603) (lf 15772262603)) (lf 13798732086116386258998) (lf 139648916504672)) (node (node (lf 131403384938639) (lf 1130531059885998102) (lf 131403384938639) (lf 131403384938639)) (lf 778315) (lf 3326223) (lf 963865983540641832))) (node (node (node (lf 79791760605864921497911300) (lf 819750796135940142) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3825655849) (lf 8781397851398063046664) (lf 3825655849) (lf 3825655849)) (lf 16577781959) (lf 3457393)) (node (node (lf 188437) (lf 1080963973644025910) (lf 188437) (lf 188437)) (node (lf 1663171) (lf 6789149499130388987926) (lf 1663171) (lf 1663171)) (lf 140203773452463) (lf 98962489376803)) (node (node (lf 57728185999369) (lf 1144031961552781398) (lf 57728185999369) (lf 57728185999369)) (lf 8707854107422429315212) (lf 16577896633) (lf 810743593928343568)) (node (node (lf 12282405043) (lf 1130533259983028262) (lf 12282405043) (lf 12282405043)) (lf 8389369933) (lf 3391789) (lf 109956800512040)))) (node (node (node (node (lf 1089541) (lf 783720899605282860) (lf 1089541) (lf 1089541)) (node (lf 134702322573461) (lf 1130534360702631992) (lf 134702322573461) (lf 134702322573461)) (lf 1892515) (lf 3473729)) (node (node (lf 11610988677) (lf 9371909855430677545006) (lf 11610988677) (lf 11610988677)) (node (lf 1564843) (lf 9076689871766028861448) (lf 1564843) (lf 1564843)) (lf 16040960235) (lf 3506557)) (node (node (lf 303139) (lf 1144031961552699456) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 1044931881714122790) (lf 118210990497927) (lf 118210990497927)) (lf 1974449) (lf 109956800512067)) (node (node (lf 97318390292645) (lf 1130494775330652172) (lf 97318390292645) (lf 97318390292645)) (lf 5704818709) (lf 16980484285) (lf 139646432968720))) (node (node (node (lf 11074183301) (lf 1135001672419377196) (lf 11074183301) (lf 11074183301)) (node (lf 65424767508503) (lf 1130538761970434152) (lf 65424767508503) (lf 65424767508503)) (lf 6778560549) (lf 3391821)) (node (node (lf 149534722342920) (lf 900818887963639860) (lf 149534722342920) (lf 149534722342920)) (node (lf 1548461) (lf 6789149494732342476814) (lf 1548461) (lf 1548461)) (lf 139104127639757) (lf 95668450738216)) (node (node (lf 810742502000967812) (lf 1135017065582428232) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047028745) (lf 1044936280431722552) (lf 7047028745) (lf 7047028745)) (lf 16443662517) (lf 138546787287107)) (node (node (lf 1433647) (lf 1130511268542185492) (lf 1433647) (lf 1433647)) (lf 6510272597) (lf 3219847) (lf 139646433230864))) (node (node (node (lf 11208351879) (lf 8855401020266358947884) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 6789077433839769534472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047274535) (lf 3309923)) (node (node (lf 1237015) (lf 1135007169977516086) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 9076545763175022510100) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 69826572574827) (lf 139648916504616)) (node (node (lf 1035923583015338118) (lf 9372081008709192351820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772246155) (lf 9076861034940148318264) (lf 15772246155) (lf 15772246155)) (lf 16577880279) (lf 1144052854756982908)) (node (node (lf 8781505959783715651726) (lf 96768029392923) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1810635) (lf 3522833) (lf 963869282075574312))) (node (node (node (lf 109960357789828) (lf 963865983540789294) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362543145) (lf 882802293115224072) (lf 4362543145) (lf 4362543145)) (lf 1908841) (lf 3178869)) (node (node (lf 172041) (lf 109956800512064) (lf 172041) (lf 172041)) (node (lf 97926681115943860034904130) (lf 9076861016248450646038) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1974385) (lf 1144013272338382900)) (node (node (lf 3154485291) (lf 1130480481410842632) (lf 3154485291) (lf 3154485291)) (lf 1630351) (lf 2007273) (lf 918829986595848208)) (node (node (lf 16308953267) (lf 101166881923128) (lf 16308953267) (lf 16308953267)) (lf 6510338135) (lf 3522861) (lf 1135017065582231592))))))
set_option maxRecDepth 524288 in
private def p20172 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e231fc6790c8118f633c863c8be719e42f945db8cf2176a304c68f0c1117c634785f087b71a641ed45c18d321702063c699018d184e34c863e8c171a9430546118cde1a2a2e9c6930ba5103e32f840e8bc3197420743db8c920f6a149c613052517063088292818f178406340058b820012231c05108c510e619a8c20804f10e40134bcf80aa2fda2eac1730ba916fe17985be9797018c5e54baf88de2f3a296c5910a59063e093818e82bf04940af415d824a05720a2c1230289050e09181428283048c0a0415b824a056a184c2f306110c3e179830e8953164c254432985ea0ca2101c12904050e6e17c839a827f048c09f45a18b1a1682185c2f306150c1e179830688ef018c5d743b388ee0eca60bc063182d2ed602f8bb49753019c5d44bbb85e62eea5c8c3f917210dc61b8830a862711741768c1106252fbe1798bee989b0ce4627415188be0484626815098a3016462841bd80b604940e7815e836f06dc14c81bc98bb1404242468986721a2262dc02d0d11316602d80789787016403c455b88ba156c5e18c0697170b4c5c54c578192315a614c20501b9306e01b80788c63016c60d45ef8c2e17ba2f5c16d1851156e09082ed0bd618c40a8855b062d315e12e80f298ab00cc5f04c5380ae01ea5f9cbf309113146079800b00f1313e0168bdd16ee1a22626cbf309152ebe092825d175d312e2de8632877b0f8c1de424f824a095423c815c82c304940b0815f049e073260dc1251835191e34c86468d130bac2188688861b0bcc1864c4585da3112292c52507d2033c1cd430385d60c0a624c12102a130a6090845f1851311e05d807682c7018c092825d02c52e8e0928ba2988b0eac18b4ba384a62e8a60dc4791835310e27d8bd087670bd403283b306510c36020830c97ab10045ea4c4186aa0fa261fc43b074614ea61ec03700f5183e352860f052530ee15c8234815702ac2314c398a421a3261bc125174530d6019807a986715b41324c318ada0eea617c2f30619307e0198078815702ac11b86348c5318a43498055183d30b60188078985700c403d4c2984760542613c3e307691a3631c868d0ab1139e0df84e6984b088c10b82a88977127425d4bb5839e2ed2231c4630629308e2ae84289843012c60a465b8d26196c207468d8c961a32316c12502c1170e2e1862c983f18cc5fb4c1d893e135a60dc25502c1156e1d3823901e5155e0c682a8881b156c20685569833008c5c04c1788de2f2a60ac2ed08ca0ea418b4c13974a18ca608c48b17bf2f9c3304b8185d610ec1ce83028a47148c22784288d130e7c18145d185e62e02133c64b0ba10996132829d04cd175608f8bde852f00d402e807e846f1a242ea4233846e0a5c1194c0f86360ed25d1c0671745303641688b7056e209a416c2b1055a0abc41644db824600ec09f44d989b6104c26c4c0b8b120fdc04a8bdb0972066c604c69d0bf719e42fd45ff8c4a17fa603c45d09153016169825e8d53104420984fc826707242c586a8804f047c01381930265300e06480dc980304940b1c47902c5185635682930c4a18525ffc39907691a9e12686a70c1b1a3c3064bfd85e6114c1874bfb8c661a063498680830f049c0c3801c8d23012c3484bf9802a10a25fbc467062b0bb418a46838cde1a0a5fac12508ea10a25f9c6590cc11a46176831500ee18c434885cc97e3288410489c896fb16245be4bef806e0c325f6c2c905c12fae158859486030bac1804be985da0c4a5f3c6910c612f9611e87e497c7047c09945958b1216525f0c05900f514962c8852507d12f7e1048433005604d25eec4310672122a5e3c2c9178d2f6e15b84b90b312f6615883f107fe0f4e20282e506db194c32a862086d30da41e9836c97af0fdc2588b7c8107048c01a8451044e050a040c083000e02022dfc041061116f600285bf0b792f5620285a917a72de432645e38d1e178a5e8c2db0b612f3e223849a979b10cc0994bcb824a094c0b04bc98a3e07b25dac12508de057a001c00300022ed20ffc1ff05512f1e15882e4978b010406e4bc38d2219822d8c58f0b612f06179830f07160c32342cbbd091519ae348866a8b87170c3424bbf86f20ebc1f44bbd8bca198a5ddc45300860c2a5dcc64b0c592ede08683e88bcb1a4c2f245e9845603722e2c5c50bd107360e681cb05512ed6218848b16ee0c0a5d9c37f06fa077a5d8c58f02c611d423c85b0975f11e40b04bad8172077a5d5cba108092ea6092847b02c52e9e2d98922974b1a4c3144ba388f605822fbc6990bed2e8634b864e973f18b432585e6973b0fe41bb4b778c521a4c3314669881e2ddc3344b9b80de29925ccc49f09a91a8e35185048d371824347869a8d471a8c35286708cef14142e3c5c70ced2e5e15181e2972b049c09482a8972706140dc4b918b1a0b0426885a097070b1c5c145dd970e0b822e4c5c90bb92e3e109861b0c0f1a643034b8d85ee0be41f44b7b96f6141a5c5c1f71713061415c82a8970f1a5c30d4b8583da06e2439c2c9058e21ca5c1c1f304992e06227830c8cb31a442f546238d5a0b842e5c5cb0c4516ee2dd8659081d1aa62d486a90c0b19e43024b7f839219c4300c6a50c012df6282859916f719cc34bc6990d2d2de635286a296ef1a4432c4b7585ca0ba635186a50c310b9e174828505cd2dce13a82c705cd) (ReplayFast.packedGroup 6 0x10cc2178b170bd22dc21a2c463167200945508acf00562db422f816f0686099c3328c47091500ae5678025154202ec0108af10082118c59c834516d6119c19a869102ce00ac58b434595e21114020834498b700ec0a04af195e2009407f8aa0988f10ac219842f162e2dc40218c6498532f3c5b54b6f887e30a2293c52704052d4e0af8b8b0c591a2601f84510456050a231c46316a51956252818e88c701f40e8847502be018c3444315866e0df45b5407d81f201f456740f98caa045457f407d81f22db418a8b170866317c09f8ab916de116403e80251542316c1a141e9839e07a21a1c021008e311a18acc670b9a2f9c62f8b6f18d20c541a18acf08c62daa18acc67062a1732634cc67004a2a84025834316d5319e32a8aff004a2a84634804718cd31a632a8aff18be0094550813f1572008403e80770176319e08a8ace8687319c5b4834318c5319e133866516de03e45b6845900fa2f72631c45318c53196113814298c7010c617431597ce317c5b780f916da11641bf831516d531865bb830098bf03e45b68025067e2a8262dc2670cca122a09fc0251542042c09f4c5783861a3a2e8c0410ba10dc601e8370868b0d146174c4b870a0fa260bc447174708940a141cd84160732522c43f0601073621e813482c30cc418a40f9804a2a84081858516bd025e0fb826280fb2dbc04b807c81eb2da4012833b1541025e04b8b6d004a2a8407a8b3902ce2c5c01f813e81eb009455080f9004a2a8460b810316bd025e0038025154205bc0bb817516722d7c5a98b17008600fc01d8b6915e22ae419e809716d6012c07a8aff04a6056c0df81cf159e021405d80aa81eb009407a8aa0812f0094550817716be05bc59c8ba301ea2bfa03ecb6f00fa2ae404b802500ea2a8204bc0251542025c5b6802b162e059c0b88b3916be305c07cc0fb15fd00ae0128aa1148a111c0a180f915fe00ac59c816b02c22d7a015c063005505860128aa1044a04fe07f8af081f3009455080f901ea2d7c1128af0812f0094550806f004229140b7817702ea2ce45af8b53162e0584033806300be2dac57f8acf01ea02142318af10c6608942e9813f0322025a0b0cc4b02c210440a18141042a067c0e682a904a2056a625c1a5044204fa5dec47b02bd01f60128aa100fa2c5c0ba816702e22db459c8b5f182e1a2657f8655804a03ec550407d804a2a843448b5f00fa2ce40b786548d13009455081770cab2d4c5b681a70b8901f65228b5300fa069c0a084db0822104c10a8161039a00440ae818f04a20aa203ec22100f9192e22881428c5f00bc1978135177a301a314c2b9172517162238140869300bc21f81bd041218bc2e28134804b00945a941bd873e0c0a0d6c035178501f60d6813e809b015c615402b88de111c316815f02862e2c0a04025844600ac59c805b18362da40268af100fa2ae401281bd159e102c5b7834916d6118c3198ba5073e1a241818b6d085611bc1a785118a3a126a03ec1bd159e00ac59c840b16de0d245b584630c662e9402d804d15e200c403e834f06962db43128b68869b114c0a04349868e0202015c02b16da0d3c0404151834e0502015c04d15e200ac0b48b17006a2f0c07b8afe818b0bb462580528057117c11181bd159e013c0268af100562c5c01a834916be31345b484530282069c55c8085004a2f0c57f80c502a10d260de8acf009a2bc4111802b162e117c027808316e210bc24586610cb20d340a7402b88be013c01584330692192c0c885110cc219640a781bf03cd144624484ff03dd0d2622f868484470cac040404d806601345e18afe809b00cc0268b6b00ba0d1c03d404d8066316459c81bd159e013406f84670692020419580530c7617bc28882390506088c112811b02160a7c16c81bb03cd14460de8acf02a60d360df81c303da14445b7434981fa2d7a0dec057037a306c5b441bd80ae01e41a68b3901020cac0de801f006a00cc58b8af1087e05a45b6834916d60e7c3148302869b02040e7838f03d906f602b8c5715e206f45b68bb516720d345b4802d073e195401a8b17087e02041958349060618a45b5434d806e0d3403e41bd837a315c5788c4d16d2015c60d4c5780ae307a0dec45708be06f459c4c29805e30a409a4c45806a01e2347c45f02de053a0ebc1d70d1d014e0298c448c5714845c085590c2218aa1bac375061d313e23c815e9843042c1194c11831a10a2605c66309092ff62528bf7810e063a5edcb7709092f5e16b82a8979b0f2c3d6469997ce2f3a349c45d062a10c4608466788760c0a2ebc5d70ccd17b616a811a8bd707e4068448f80b601f2246c699160d102e02d8692880f123c203848c82a3048411d85eb02da05442f6840b0b792ec61ac808a970727941f446a58862122234ccb0902da2c02349c1d10d1f11d40af468b88f60ca2292cb8d0a4919e62c48bd68cdf0adc605465f80862ff232ec12517610dc617983708cab015c03c465380c6315a291c2f30a45192e08f8bcc8c9316245ed459b8b12166a09bc11f026d04d608f813485ff0bac17f464384da2e0a0a9c12102a50c5e1768316829f04840a745a58b1616922d3c58b0b4d165e2c4859686330bb418c45998b1216622d4c58b0b51189619c8c5a8bbf18942ef46418caa194a30bc6550c85175e30b85d6800b192c00246398c96)) (q (ReplayFast.packedGroup 6 0xae41fd80a3022608940db4cb585ce187c2f985db196a2014476889300de05240bc812b194b32940db4cb585ce187c2f9861b0d2e0ae415883f70bf2165c40988f7114214bc037814902f204ac0db81b50546042c11a4cab89ba05f40e348ab830a0ae40518b89042a06ea065c56111aa22cc06588ab10de12ac45982b119562f1a455c4ab11aa0ac4621856711560b1c1728cab8c361a5c6554cad9846310a065c5b50195326e25c8c9a819722cc46980cb10de0ac46568bc6819722cc46982b1019632d4469882b096622cc1588caa819732dc462818505b6163c1fd82bf01460aa40dd8113007e032a65bc2b10bf232d635085cb05ca0b1c4558cb38ace310a658c57b188532be26e8504995b186c34b85f9071623120dcc2bf014606e2655c59907ea231a2b0c56111ad32a615886090cde1a841468ca38b960b92649c2d505512dee2fd8b7082a300ec0a8462989622dec2fcc4b10bf115864be8925056216e42b084ab1926328c2cc4561924a15846558499102e09fc173861b0d2e32a4492827f05ce18742f1861f0be6176c30c860b00de0ae461988fb058e32b40a48629114932b60bc812b045e07c4125854d0b0d30ce0fb8231045e034c095810512da05e41e080df028e30cc4bb4cab856215ac651c6a10b960b9c13f88168ac32494158828111f62dcc30d86970ad615ec65184ab0ac1328e49288fb16e6186c30e85e30c3e17cc2ed8697194632a643386090722256a653c4dd038d328e1358ca30572205c03788fb0c5222940a48179025608d4069810501be039463f89768c5307943148ca5811a0302651c2b90546085428f81b48ac3324c2cc4157885215840ab826099430a8c0dd4c9f8a62196a64ec1b7037606140f6456b8a5e324c2cb45618ac215ac2144c9b812a066a64cc12b03e208ba64bc6010c313256085822c89d313a4275842899270fd44b64c91812a307263fc31b077531f613a82de98e70b441d14bd58b162f5262fc32f18fd317619f8c7c98af117c6394c178562317a055c051015518be21f862e8d270cbc3494a45889e305a333c2d10ccd058622c8c5c8097012c0b041bd8092315a016c02d0379031e08380c6839b0b3c0e64509805e2912238c4710a111a461fa869098330cec60c402b805a00aa2cdc2b70b3531ee2278c7a869b010c1a6468b80ce1a2a647c58d0586168426584bf07d20e5c2144c8d822617445cf4c8b87de10120e6c4030399322615782de982f0c1c1fd8c16990f0b6405c811a990b03c42f64c8396f216a42d283d90486183a5e9cbd30b4d075e15c81d7045d308e2b18c2299030b7408d4c7f88ba10c460380230cc619845d28be7060631b61e08c6c8d1f01243474c7d88622f6c60c4b6f8bca2dba63dc041061d31762168c5c97f32934562816f15792aee55d8abd02ce29325f9c4df0aa9053e5f9814e97c700bc21f8be2802f005c5fc4375889600f41ba4c7988620c02284c49f0b56142427e4c778822142a5d5cbab0b3130fe01d8c768b87170c61f4c77889a06c40a04c6588a23192288c4470a2131d6025862717ce0582639c42d02de12225dec067177931c60cb8c6f8bf6187a1a5c56507690c2e225803706960c2a007c00f08511b3e1ce86ce98db012c18b42f385e60bd41a84c6b88b6122a185c36f061531a611e87da890f1404243478185ea0e223bec78107921df2633c2f905ea0eda62fc3f10b9931262b680f107711836163824905c6183430e4c47824e04940ec4c2981d203bc00e45498316077a2a0c5410a9210a260ec06f0181305e22785d1185e30160508112833b0f8c1dc4199833a0a1c0cc43bd877a0e225cfc35506ed142e2858c1c96e30abc3244b6d86460e220f0c4fb03bb078414f81dc96d715946214b6985d2169a0e2c60103892d7e23c815c967305fc3374b178732034257fc05f02b52bc61ae808a959f02340ca46958d2a1662065c0cb01b917e61fb859884df0acc0f9826f025a08442fc819c9573138c2d2469582fe1a5434e86010bf6171c0e3819702d2140a550c451089a1682324c17f0335166e25c83f70b3518261fb86488bf318242fc46a382aa301234fc005081d12f626284bd08511a6e16585a68d230ad429a859686870d1428283d7068619ca333c4e30b5118fe0fb82308bd32e1c2cb45d3889630ba2e7c5dd0b2d0c560be83148b9b0b8424dcb870b3104fe09f836485270ad4149859688cf11d40ae446382ce2c7a1d1c4e3068b1a8c2d443438c260daa18ac12b03650a4e34d821283af0a8c0da41cd8aa6169a09fc6170d3d03e634e863f06d503d622380350281026601781cd173e2e02010c0f9004101f60e486050525011e286849a80570e8c333402580be075a010c0251542118c59c8af10042059c04c803f162d008607a802515422b3c023802116d2008c01580770b9a2f9c2318b3900fa0df4614402b804a2a8456780bb005503d601080f481332bc42318b39004a2a840b3816b02de2c5c5af8c1716d90086010802b827e2ae2010c02b16da2bc4020834308c62ce40128aa102de2b3c05d80850042011c03e830906c202642e7831500ed02660128aa10042174c04c434388c62ce40128aa100562db422f8acf02de0cac1a185cd0cb2011c62482670cca119c1a28b5e88cf118c59c845f004a2a840b78af1008208ec57f848b0192) (ReplayFast.packedGroup 6 0x34c4652856b0b6a22922b5c2b905920ac4172861b0c3e18742f985e304fe1a5c140806f0b6a15ac6194d31994a07dc15882b90da61b443ec82c905ca186c34b82d5050220241fa85970a5e08bc118813901b20bcc08d80ed021600740c38af0994b0ac465f8d2305be187c2ed85f31a620e3c652888d079a226a652c06f194a23941e688f0994b05240bc812b0a3e14546524d339a5a147c5374d31871e34be3fd83cd1011340e297859707ee340a696cb5f1752056c03183ba9a57020453e8d2980de01c43fd4d1783ee336c5c585911a2d349e1638c7c9a4b00cc1164d2384fe09d43f34d099a1223e2690c2b10b2d347e2b785b09a3b0f642d3455d8aba0aa230bc4ed175917f630b85fc9a372fd40ec4d1989c61412125c24b0b49345e0fb8b8b05a6164c0ab45618ac2065268ac2b9194208b2278c4f709e23372689c08d012a044c1fd89589a2313240db4d0586aa0ddc1c58c6296e32dc415785f71a0906360c684a89a1f04ac1174d0d85b613dc0ed84791981075e16e846703ae3302685c58f0b1a25f2684c8150292228a683c3dd07c60dda682c61b05c934060948ce299fb164c0c482a899b70ae409d8547045d185e17e861706d1325e64181c69883172405f4acf857616242fb85c1193607c45678956984712cc0bf8196980b028c66d4b238276151c1194acf845a0fec0958acf02250bce05b82f284970a3c0e0824a8f0307e45c4465d816a1e02329c8810fde07b40a48b228b5f036c60245ad84ee05245608aff1631165609c80788ac304ac116455d8572068464a45178376145c0d944c58572131409d81ba838b0b245e3817f038a1862209c0d901b600720dcc0cb0b6a1582065c653042e032c2b08595037207ac66085ad0aca15cc2d7858f0ace075c1588cbf05ca186c34b85f91a120fec2ae82bb045e0d3467882a9082611340c78359013a0dda2aec58f0aba1594620456387360fa20dcccc10b5a15cc2bc81ed03710bce058801c83af058c32e805f190106e6660856705720ac465f82e50c361a5c2b285af0bf2163c5ca82b10ace32fc172861b0d2e15742b1815d1a122f440eb81b9027204ec0c48c23002e01e41794bd18b1e12ac26784c317a116be4b983c112d116ae24b85470b0d16562b080cb042e194c2d785ab09ba0ac467e81eb1a0232fc172861f0b8e325c2ca847f0a06119c259881f106a09cc3e74595856232fc172861b0d2e16542c34c4183f20e6c6204c97992e051c6794cbb856232ec35085cb178e207c6548892992f218c45082c902fe2f1c64b81c699fb16bc2d584dd0562163c67e8d01197e0b9430d861f0d2e171c2fc8d0508fe140c2558d069a1323b444982731009341e0f6838b19f632d2682c2b10b1e33f465f82e50c361a5c2c385f90a5e165c681c3f507162522680c1f704c6098423a806302bd33f615c84dd11420b245e386190c0233f40f6846719e533fe297859707ea25a267ec1f704c2051c0e3817d055133ee13a88ec99e7228447b881304e705241398b188ca733cc2b080cb042e194c6214bd18b32308c1f58b8c8ca715cc5e88ce505b602e464381ef0ca533e61518299045d1e06057801c85ef0bdc3c0465383be077415182990ca608c267bccd705460a6467845958a5e1652296c1fb0a5916562ca8597096633d61fa885699e713ec2b045c38b8600aa678c22f046233be01f814099db0fd45be4ceb84ea20d2674c27511ed1d2e3a5874d0851213e259884e99cf255c654886299cb13ec16d8cc1030a02e4643847703c52f462b28bd089530d6c2544ce383f2007266fc3fb19bd33860c282b907f6028c5c481bb0436044a66fc4f109ee0b6c2c78b8d19bb0ae45c48b9503f610a266dc3fb0225336661f82348b93172431042178ac2032c2da821699af076c66981de86b30d5c1ac818e98232e5460882a899ab00ec2e24cbf859232fa669c05f0c5933463e78ca91009331e0d88234997f0b1c43b4cb983f60aa2455cca104691a56031865c8bbf00640794217842e177c490883b056e12cc14087ef11ba32c444082cd0af60b7448985b107ea137434a45df842e22ac2ef4cb781be046a455c4ab05720a043f788dd00de32c444081ed059a05242bd82dd11560fec05185b10226119c06d8a6f00f22f0c656c057190122ae49089090b62137428286790ce20a1c30081c68bbf085c49082810fde237403785df03da22040a48cb9096232dc48445df8b1e0b6c2ef88ab1211177e0c282db0fde01bc49082b90e221c542c783f709622e2410c82150376023406085d90bbe184c33e836906d6141c28282fb06a611fc26e8455095232b265cca85164232ae02d815a842f32e425582b104d60a0417386190c36180434b859907ea15ec4b4821718860ac465f8cc710ad085e25582b104d60b9c30d86970b320fac2bd83f518860ae430c86010502163c66780a3022623c4404889b042e0b741638149055232ac2d84ccf895616641fa83f71291333615c8113042e2e22665c089031d332610a82a8997309ac1408cb91962331415882e70c361a5c1c58cba998f226c47882dd059205fc0a48ca70b61331613582e70c321804431881311ee2284163817f0292071c661c57b09ba330616e85b0997f20243e78cbd87ea12cc2cc4cbb8bf2213c259859907ea252265cc28104d632c40f68cb5196f))) (q (q (ReplayFast.packedGroup 6 0x15140fd809f0b42197426684c10356346c0ef4179803e087444087ef0306007c13582b90a8a16dc1408b91124223741fe806f12120b340a485a10b6612ac49284e30a0a0d1433886730cea0f5c1e886010c2617c41b581c702f2023418a4183803e087c0c1822b057215141fe85a1035208cc06d801f0b1a0ae45ca81850f022e240fd85450b42133426081ab171a10a432e8af109f20074128c15903c508ae00f821d0305087e00f818305b208762db81ec8307119c00f858d057215745c48b9507fa2c8c10f821d02262e342c683fd045613040c282510f0219740c185410b3b05640ec455d85b2119e233801f0b1a0ff4591859d04570ae4115855d054608740da422b857206dc115811296470ff42c682b90b422ee41518b25164608ca592c2b904362c925dcc2b90552068c117446785aa007c15c83fd05ba2ee42a285a10956119c3f787d90fce205c4098b731637138c33bc6770c3d119e15c829d053e2ee466d801f0a8a2e4423383fd0b4208bc0d884ab023232b4661815d19562c6c2378d23149a2aa4669c0bb14f9330e6588d2319e60b9c5608b190c3e070c33b4cb19a2e2372656c8811136348c5a2839d16752ee62db801e964b06c4089456b80de19fa02bcbc300ae01e210ac2b9042a15aa296ca6502d229ba233c30f0cbe00f40d94251857204e4699417b88ea13f200fc01f05b205ea127c09b011505ee00f82dd003e05ec2968b2504a202be5d488dd124a1fbc127846715fe056c655806300de02ba592c52d02f6249400f8bbd0fde0a74592806f05aa046408b88dd08ce2d7c057c0af077a246a58dc7ef1a1601bc16a8a7d04ee2372296cbc90a59298606981048a5b05ec00f82d511ba22043f7806f0cfe02041c785b889030e5c2af853f0a59057e25e84a9085102be2a980e514c1007e00f80af02be2c6c0af801f030a185c2dc415f815e007c0e781d102be320423b8cc0815f007c0c28481003e02bc658815e96a715ec660415f803e07942dc40af803e02bc0af40b58172078a057c17b003e07942dc87110e2a13ec2c78781030a078c66080b5015e19742b980db19c52c8e08581b2963706142c78d0d17162d4c669806319011d3e0318c86870f0e1c1dd459583ee097a0afc1850901007e0af8ce102f62f240af888119860644102828111ba01bc09b867f0b2a007a2f3c059195904de0378d250cfd007e0a4867f1602307c040807915ae0cac00f8037163610fc09b85e7177200b233fc14914dd15ae0d182a882bf05ec33f8b230e9e07dc388871502be11e42b582628cff05ec6a288dd03ee097c38887150cfd35160bd88811792345c3f74d2f85e6046a526ca4d1a5e2b0269fc98b140205dc503474f80be1d3a69ec355071134e61f383889a17016c6854d2f82ee2b1255eca6f157a02ec5524d2b940227bc0b5898a99c70ae411982310272338a692c05900ad345e0a482771631342e15c8c1f185a01e409c822d054606ca670c2811645337e1c78080999f0f0448d4cc382f61fba65ac2a907ce022a62cc47900be057a5e8c21b05512c9615c8c5902723492591c15b15fe1d3e031811a8cff03b42b5c0e7057214dc0c3801d0552026c1f38115011514de15c813901b608b2278c1f70ace09820c1c09f0305120605c81d8849b002c07941838572042c04d8ce3045905ee2b58bd1049a13c445182c9102a09fc17386190c3e18042f981ed11462054037897b0ea61d3c10282811a1205e40bd8481086616e40eb857b0b022c9c6608b250a42137429b81c70cfe060c2dd44f197a2205413f82e70c3a178c30f85db0c322de4126806f05720a0447c82c709e207344ba80b9190e037c08280d312d60f34060893f011a0c6c08983dd07be303c1c4854d09ba1692278cbd1049a205413f856b12f60b9c30f85c70bb6061403782b91a1625f416d8b89042a030404681bb0956330c282424d97a2205413f856b05ce01bc65a8d3d17a21d543a88d1711f20b1c30e85e30c3e176c30c860b04fe01bc685897d05b62e243c081f1199e2c8c05f80a71902037c126854d19820b6c2784ccf81a6036c082865d1a5532d640a827f03da29f46678d0919562c62651cca30d412f4669f8bd1196a15ac65885b897a332d45e886a10b96337c1734bd1996a2f4466fcd231a722e2c68b858f0ead2f462b582050372020465a82b11a5e01bc4c685b907260ae416d8b9519c22f442678cdf1981350e25585069a83100c3334cb5996a34fe2b58d3d8b4616e2695c0df190132d610281b9196a09fc6974cb58ad607b465a8281199f07dc50085b905ae159c2d8826304c211d40768b52996b15ac173861b040a06e404081ed0562162465f8d2b196a05f4697806f131217042dc85850af6075c5418a8b14de090c47b848311c932d62b581ed05ce186c34b82b11a7a333c65a4d3d857230140518225036534ee16c8b889a7309fc369456b8ad634de0f28d35830a185e16c86169a67027c0d9456b8ad6205413f806f05ce18645bc85b512fa340c0fb82d5050225ac1e089751a6315b407882629a07342447c81cd071e25d4652c0811a6530ce09581788ad73294698856b050230cc040806f04fe2f2453e4c3385020ae415882cb05ca18742f1861f0be6186c34b81f71a0608bc118812b01a601bc13f8179020a051c06f82d504bd015e02b811a8ad7) (ReplayFast.packedGroup 6 0x4ac49288fb055e065413a86190c3627fc4fe85f70b3a183a095c17f018e0aec1fe85450b4212ac00f85b703d616342c5814d02560abc0ca86190c362de42fb867103e217041ec89fd0cce33a2095c2bb0b1a2e541fe85450b42248438a812b0226035406d80d905e634bc6148af1054616b2095c4e3095602340858233025606642fb86730a0905360bf80c705760ff42a285a1095616dc14e822f025605341578c710329053615d829d045e048c118810b01b2036c063858d07fa2e3408c8117053e1684490891301aa2bc40a6801d12120c8c69e8471077507d627184c70c31060e06580c705760ff42a285a1003e16dc41d8183039307dc2d6418390ce218c27184ab106a19dc5b940cb818e0aec1fe85450b4212ac00f858d103e229444082cb055e065430d85f7019607dc59140cb803e2204452881f055e031c1fe858d0596065430f85db0c3617dc065889306aa0fa430c8b790de21bbc15d85450b4212ac43b81cd113a0e6464785690642071433882a30392044c06d818283931bc437780a105e619d20e2c1170775065615782e4829b025425a83f302f1032e04a8c1d0fb1031e00f80c7032a05340f580cb10ca248c0bf82c9055e0b9430c860105ba07142b384f10b62051c65341c583ae23e413a8d091631032e06382dd032a007c0f5814d0b1e0aec0e4817f0cde07d406581f70ace052c13182a90b620e541ac8bfd07f614942d681c48197031c0eb8195029a072400f81eb03ea12cc15b85a3040a118c2cc83f5122623c40658bc704ea24bc30f8b1900e2176c2e380bf03861412231c6a10b962f1c65887ee872b32ec48441f58392007c0bf866f056e168c15d82051242255c0658bc705920fec30d85f70d2e33fc0fa8ce903ee1584231822e83eb24f403882b713fa29f456785e701b601ea0e4c01f0b46081441d80cb108a0f3442b41c587f60aec682838b191a08ba0a6c01f103e228c0ca88a109660adc06382dd110207140a685670b62226c26e8cec838b007c40f82b70be2186a0cac5b5018f16e40638b0912d5031e592855d02fe19bc4d18b250aba05fc33780c703ee052c1c68951078225220a5c2d51a61031e592855d0b4a031a06acccf1225031e0bf866f056e2e64476865f014e0e34168817f0cde0adc2c489090e4a1ca44a48603178e071413a83f50392186c0ca84e50d2e023c04985970a6614c40a580d5072a03840fa80c68cbf0b440bf866f056e162415d811b0da6037c5e386190c36187430584c70d2e178c272838d0e4a1ca44a4827507ea06542cb808f012614cc298865f03e2092430781070295197e118822f01a6197c08280bb073a2b225ccc52f0da62f1c30d86971731169659285a50ab91cae5c683fb0e5516960bf866f0b4a23b415b8bb90c320e34233890897732de40e6838d12a12e662cb83f5071a25222d2c17f0cde0adc16885890da62f1c30c861b16f21a5c2d284dd098e23b61c688ec8b4b046414e82bb05ee0e34393894907ea165c29785a48da70e34484455d964a0aec00f86e50dc615740fb82d50da608c442b80db01b234bc07883c110b92e263028c5b04591576592801f10ce0b4437186e5106a20ec3698bc70c322de40e6885d071a2e2400f883b178e18742f18ceb0dc61b942ae80d301b6036469780df020a01c41c788448abb007c41d8bc70c32182c6758835057608c40f88b99014e079c2ae4b99803e046c06f8249029233425c4c2bb053a169611880db01b20bcc14f811702162bc400e8323171215342d283b709ba0f8c5b64b898a1e0ef2592c8a3003e207c4408ca9071a224a302c22d08a208c2301c2af0c0618142fb861f193633ec6444b2385aa19c24d1c38d12b5118e157817f0256065c2558c231a0a339a0cac5f70576118c0ca89a302563082584c38f16030f3449f45618576023408585608da714bc41d886505622f1c30d869719ea165a34fc1f7192519d637886ef0576042c050809d04620a740fb8877039a2274614811a88c717dc23185c08bd3119c1fa85e88ce308bc154812b02fa065a2f8c6970b320fd444d45ad845e1134678459d9932065a2cdc06f1029157641a85ad0f9d150624f8c7709f914b62268b98898f0b443008c9688cf0b2c172414d997e31f443b414b829a052c34f424b859a2de4305824b0c1d118e0f88d0f03290d0e03781048457159c131421d856e166c6048c9a84330b3416888fa838f05cc58f41ab86c631820c1c877114a073444e8d2f05e62bc4614417985a2138c1a1401f830609ac00f858d057205e41fe81c7030a0b641548781172a333410c809f0136168417384cd098206ac30f85db043a1b4c66e865d0b3a007210ec08d1839085629085c2838f007c10e801f0456134426384cd095605e41fe818304d6163415c8545050216cc2c282e70c3e171c233821508c6071c08980db061e015c10f8ba9062b0d441c941c7845612ac00f84c702f215142d9818304d60b9c30f85c708c616341fe8467042a0ae45ca85db0b0a0a0404f831503f2071a231c7d91026346440b41c7838e087c0ae815b083a018c697421f843e2c242318a8288cf0ae414e829f062a06cc1128112862b0ae40858cc68457007c1fe82b90a8a168210fc52d02de05d458041c7811a01ac06041798306007c2c682b90e2a1c440bc818507fa0b643c08b89199a)) (q (ReplayFast.packedGroup 6 0x57408980d901b60e442a2815903de321c0718057171a05f4151818b048210546148063044a161406a81dd043e2af417384dd0f9e205c3f38619055e162c1658c8282bb0af41fe85450b4207bc16c815d02163362250c5b70189123e1c4848386360e4a239c2af0335118e2508388882b0af42d685a087232e3432e426382162e2210ec011000e029210cc355071630bc5ce41b98062123a0accd23090623720aac4b912ad04ae05c8c8709f6310c69e838b07650316062801f0a3e07ba070c18b013a2ec2062c12b05020312063c0b902a9031609580af0af6310c062812b0b360562062c12b003e08140dc80c501c2031c2d18ca90b7234a40378391100906e6095857b015e310c09581598b0a15ec05785b9017213b466f81dd15162a0c61b838f07122a041f1833307520ed449b415589da0772095c0af003e0aec09581f705a607d40aa87510eaa085c0764155825602bc16981f70576007c0aa80ed0a5e08642c782a902fa0564372821d0e5505660fb80ed02b206e2076c15903ee03b416982bb0462036c06c810b048210546784241803a19740c58cb484330564158852f043207dc0dcc2bb05a607d410b415985a6049462381150b29055609580af003e07dc07687110e2a0aec16981f5042e08c411780db01b2197400e818b02a903b607686a282ab0b4c15481d90fde17140aa80791a7d04ae05781590b7213ec057815902560a8c2dc8d0d08c6335a095c12b124623e4163801f10ca09d4644861d0bc6186c2fb89fd140227fc15787550ea2118c15d80af055205f40c585c10ac22aa468980d301b6036432e801d158202ec53e810500b6090458c412b88c602bc09581b909f60a8c5d680ae837305642dc412b82b2118c15d80af003e08140fa84d5025608c4117810d0216090c2dc85a30372318c5cf83928257007c05782bb03ea14bc239812b09e20aa40be821d0b721cac27984f70a8e14fc13144f38ae63302278ca01141212cc67444d591ba20ec49084b3057613c42d684d489e320ec49084b3057607d423984d59682120e13b87ee88e7112426a415982b20a8c30b80ae827b036c09e823282b3118c15d801f02b2219447c8923058e0abc13a8a0119120aa430d817d0bee1584554896b012a25641c88b0082b316d40ac412b8a5e04aa0acc463015e0564276847288eb188c2d44473815e007c2398415083a33da239c2bb045e048c11880d901b602bc32e854903ba1d3c00e41598a1e0562131c1f508523044388870304ea28020acc53f0a8e14bc00f857302560adc0ac871504331d6c2f4873882b302bc2318263057607d4214821904c6036c0ac4219815e0aec231801f045a091400580070076044c1ee821903ba046c61b83b501e504ae41d812b106a215c16382b107ea173a0acc0d90cba15240ee81590039118e16c80ae872b062c5784263824e04940ed4245845a18140a04243889a135210cc0b9015d085e0fb85470a7e055a0fac5930aad077e27984f9085107260be81de81cf03b4073801c82bb0a8c071c0b9190e038c03181d882b7164465c4137807200ec11940e383be076423a862c81c3166c10b8d288113022432a40c780de1fba062c06f0f9d02be05785b3018e0a040ad8219015e0ff400f82bd018e09ac2a285a10b6e07240bf80c500de1fbc40b87e710260abc0ca858b03e9031600f815b015e15142db80c704d60af41fe85a10b0a0724255857b03ce086409b808d011e0254049811301a6036c06288dd11f623dc58d8194818b05fc255821904860abc0ca86190c3618742fb85e3032e041408f80e301c2098c1228ba9195605745408a8308ae0ccc06242638292091c120881714262844125424593da27ac1318b2684871fbc49289211212035427184bf1a5a194c27e867f08e62f0c1dd4137815e0af41fe85450b4212ac00f80c703ce056c5b888dd0fde04dc0a48a4b19562a9209bc10b187e08d414e87ef19c204dc616867e839312ac433883b10c6060e58d82e682b702bc2d980c70502229443b80c704d6007c40f8881055e0b2c16f861f0b8e18645bc80af07fa0af42a285a10af616dc25581cd1142227444d81830636303c1dd83e3022a32bc1c440af818e0a0405740cb87f60aec2d740af815e075c16e801f0576079c06588651146205468488f900de04dc5378c1f185a344c55240cb803e031c0f380af03ae168c13582050b12085c040815b01960ac465f82df0c32186c2fb81c902fe34a453789890c1e15ec2c285b515162a0c6628243184605a43f341c9810220d43e78d290cfd032e06588dc82b709ac40f88810fb2223415b8cbf05be187c2e385b516a6228426e84b30906140a057c01f018e09ac0e482190b7215ec1ca80af12fa248c40a82af05be01bc30c8b791a0502be00f80af0fde0e3466840af803e031c0e4839502fe19bc47680c7003e08641ca82b700de16240bf81e704d602bc16f8619071e02044c4867f1516183c0ad824500c62972057c0af071e020433f4395843209ac4328867107620d43e782b105be01bc0a4861916f207341c78ca510b90d6660f8c2d0225098e122860e839316e444d838f03070f3444640cb8ad61fba063c0c70b66032a0a6c39907d104ae675883a8197031c15d83fd0a8a168400f81c90196060c0bf80c705760ff42a285a10956007c2db81eb0432) (q (ReplayFast.packedGroup 6 0x12e0b08bdf00950f2637283be878712041da856902bd0e8600580450a360e3410b838f10c6145419482b9036a34d417b83790dca0e841dfc3c30fee0efc3fc43c387920f0c40343a189020c840af43298a8e0ca210bc57b0b0209ac0058d35008a0e3c2db838d0b6a145423e83a107120f8c1da821688fb1c9418443a1808a002c69a838f057214540da85850b0209ac2db838d05ee16d410b84810642057c194c13b08a9057e214818902bd085e337881f101e0b9c3108641080a10041ff889f0592085a15ec40107a509165418a7f065e2a02005c5150a3e002a10bcbd912760f244b341fb857a16820c6c67f0d5503b65e98404818f100434d407380e60f241e187ac812f11dc2f68b5e80170aec022850f05ee146c1c7838d0b6e07ec2da8097018e185c0ee8c87031a0b6462385490b0e0ca415182a700c6085c079884f0016091204bc2bb10c619bc0768bbd0712025c1ad835d031e1a7c6968b5f08f903b6372876908021b9436682bb05ee19bc202864d0cae2de42e5853d0742120464285570a9a161c29785470a52165413182a3095203b42144595815e08f455e45298a52204c3f445578d36169c3f182cd0fa50e864078467103d0de65d48c850d150ca66428c37064b309c1c4424d88020b2c15783d28443100416583d283f7147c287857b050216142c085b704d601142da84ff071a0e3c110838907c60ed433781fa844309ac1bc8c3703ba0ca411282210b2a10441908325049a0502194c66f043e1d84378422183ba19bc1358225069a165408b806506520ebc378876103ba2fe411082a707d204442ab80bb157a2a1c5428a5114fe2a240e183a106c6223a378c8a10efa0b24378459583ba19bc08d82c50b2a1bc403787618ed21d8420084050cae172c17387f30fa62ce43e346f18cde22842fa82e707a6186c20086970f721dd430487aa8b2b297407b8a50884b0db417340198032002c05241b5824606d220ec3fd0b41011628780448443087c1108a07131605bc4f741a185962f5204bcd3f11b501161c6851f0b6e219c1c785b50a2a146c1bf866f10ca02dc05c81150232025c05882b9008a107468081a1192a06da20ec115023202dc05c80970b2a109420e8c670ae211f62c3852f101e1bc440f41a1822a046405b80b105721d8c680857319fa11f40d04865822a21920d0c13b024602dc05882b901a20bcc0d08428836b049c0da48df87de0fb448248db940a262c5038c5f140522ae1f883ed0e81119e158846690cf0e3443348a1879e1e52449c3cb0f2d034615d84131a020342433c115023202dc05c85b70cde0e3c05385b503ce146c1bf8865012e1b943b487610802101432886570bb6172c29e80bd012a0f3c3e4486584d615ec1dd81fb903e0b9c3108641080a10041ff81fb0ed201cc49d4557955e2ac45558a4b0aae2aca04bcaff189e025a3d3c3ef07da1e9a431cbbb060e16fc2278232909f04345c68412906b0f2c495482f87e20fb448b46f190261bc240fc3cb078a2442409c2cb0ce9203e1e583c512c9200e1e589188de31bc416386748f730f2c4b846f191fa1bc443c472580861c923b4c3cb101d1b361e586cc83f70f143dc404581b6027c09c80451a2a160439241f983f207ea2b1c581046907ee15281fb0ac51d8e05882bb1a0208c4117812308251d861e588028a7b1d8c3b48bc70ec106860d0853c8f43112c183475b806a314a110c22119911d3e2c781f717ad1c9615c803d008222aa378c2c90ce91b963728b19163e05dc53746e58dca2a0c0b68a7c8dcb05bc0b58b3e8da70ca420d839a8d4f0fc469046a387e20fbc486467f8c82101233bcb8705cd19d61588ca31a4119ce13a8c168ce31a5c30444218842063a337c3f107de0fb44a640d1822600741ee80d08cbf0f8c1c4465594fa03fc570464987961e822fac2af05621dca2efcc4105cd16c640d82b71109004600885de8a5321c446f878d11b62ce441744f189e219221c8c2d90721096612c811a89e313c42fa425985520964294407380e616c2007cc6508a2003a294c0cd0a52080a329c12d0fdd192e1ee8c0e8c472e1c5f6460d89260d422d6c2bf180909061208864830316b460f408f8302023c0cd44d585b21352302c03f0365180e15682af105518060788c868be317042a5424b96f2162c68e824a80d303bc19180688bd30ab417245e7856216622e0c55f072e0ed22d8ca8306662a022d7c39901a20a941f445ad802603722d2c00900320372103c09f0225065e2fb85c1040e065a0aac15512b2219425a897a82ab0554258884e82ab0554431459d85820aa22cdc44d09a515ae2b385b087230e4426a86188ac314ac1cc82028abb0b2c23a455383e6154a2abc45918b9154e136860c8a7b164410082a88a7314d41fa80d7052514ce15a85f88a630e0408d44a1882213f2072c0e50941140e046851689f70b1c16588fa89ef0b5c68f44f388da10a2278cb790ccd0756348896c8113075404444d58c16183c0be8c870172037c0ec8249828e0922250c2cf0aa61a9c0e64415888e050a204c4430a95031e6438477018d0e4616382e284831a4442b415d8076192a076c32108f9038e29e84090a7103161578196815f2aa46698ac0803f0314057801f094207bc0718545050203b2071c0c50b6602bc2c682bd05b22e541fe801f0942) (ReplayFast.packedGroup 6 0x1ac4f7816f0b06012e1a382968053280c01484310446283422c848a8053088c3318ba5141230fc4d0802918f20d8428a804a81870a9c150806b97662ef2025c5930b1a166a016c0290601000e111802d00961174001868900d62f74626866117ce014c4da80c3139611dc5e789b881871174061406b80061a244df806b01ee274a035c0030d1226fc0d680ff131d000e025845d005a01ac18882230d82000c245866117ce014c4e98141035a31b44c7414184461d843fb4003809600b462f845d0446000c1ce8999035a2f744ed866117ce014a001c04b005a088c22e80030d25012e016806b0622088c1f28a27009628f41ce87f706a206b41db89d70756201a025c06b144e00b418882230b22163422886891386152c1cf82270fee1f8c1a8402d80d6050401689930a3201ac0168a270282264c51e8c190c4e2f9c21c8a3f020615ec50d402d88ba0504111802d131e05bc4f98a030efa06a45158a2902c219845f3843900a628bc23b89d2805b06ac22e806b062205041a8840b0b0201ac0a0831106a211740d5840b005a12ac22681a90afa160c07f89ba805b01ac0a0831106a211740d5840b05da088c0168a0f141216341ce871d1266262c2188c5d183212b4313857b0b76148450a402d88ba05040168a43086e2652016c06b02820c441a8845d0356102c016804b03b62662025c22307ce0f842c6839d1266012c25984b110860744495402d80d60c441a882230efa00b44cb89990486012e1ce851f126100b622e8223005a012c523402d88ba317427f850102f615ec016440b9a7e26340d4816f0aea27c42058a2118ba13fc280817b143d102e11183e707c211443448151137a0ddc20589a4835701ac188814106a2088c1f383e104d605dc0b68d3f131e261c2c181a903561144344815113020ddc4bf840b873e0d8c49541ab84d603f44c184770b0d05060358223006a18e42288689010605043d6876908621fa44de816d137226ec0d4840b034e27144e3899d02c200a40d54769844601ac01a863901061eb422e8a170ed205b44f98a03081628ac0b0866117ce014c4e98477018628ba3f4c22300d600d431c80830f5a1174312862717ce04042b980c314451eb650d8bc301fa275a31cc06b0c721eb43f1c7d5035a275a3eac0fd14351eb60c089c3035a03dc4eb46398c7231142c6858f00b2273c332c51f0b7118e6360845d0446014c31c8665090a1e8e27f875a8dab1b5464f880a8efb144c0bd4181806a08940c04763844612123b0c1ad06a11b3e130816b17c907460d3837682f7164c2c781d102f5160e4ca81a9131515f601f8ba28aeb28740bb89948a3b28ec0d48a0683b705bc4fd406b83b61474035831107ca15341da84470b26164409184930852280c1d48733073e0e744dd8689141d01ae28e81db0b06111c2c985910246124c2148a0300d628542ba857d0ec211dc5078d2b0d9d1d860818760886f31d460c402d844628ac5208a49004610dc21c8633174a2e040168a470d12271a28ec51d0eb716342c785b883b7160c3ad81db0a3a1aac1c941db888e011c0358223054e0a842c7851b175e076c3b185851a551d8e40087fd09c61f523adc447008e160c188822307ca15e452483b507521fe4392c06f0f45160e2c1834f0eb60c4422380471a71160e2c187250af2266a392c999131e111c18882230b2616441f281230a9a0ed41ce83a9125a1ccc24984288b071a244c0858302022632023c469008d1aae1f383e1035219241bb422384461aac1958c630e491aae19586ab052e1d8a355c6ab0b7a0cac19f8c63144d146634485188ed328a40d48a028ec71aac19587628d570ce42de833b13260cac14b45bd8246111c279457186fe26c218cc1031431099e29086aa84bb164c2c882f50631030e1d48be8812316442c7847904ba15c203bc37d1455012622f80490242280c2188581141e122c01182eb0cc619945d2826718f200ac03b89bb007e089406e80c30b7a024408589a08d331a64502451981fe270a279c5930b220bd427941a98a3206a2180c363060106a62c9858d0351090e2c9858d09fe14044ca81a98352090a3b2c37d132d1d8e631898e890f10b4243476181f62742392c725131e0cd45124725865a0cec4c846f186662862361c45d08be27d2360c431085e28b2232c3a908ca1562355c20d0b851a7e11284da829f117c0a7469b89c62f52254c2b7096612a20aec22702b919ce36186c504da1b02324c1a719a9185e16584030c2b2da4233418d8802063434d45ed825a09f458340ed880203b22cbc68b0ada30da2cac1f301c9156e13585868aaf0ac4259849b032915262a281fa8a8f162c0bf86150ccd14fe1f683f110190e5605983948a7b01542ad452987fa323a254c3f1175511f61e783cb11fd0f26167887087870b1c33943bf85960b24163887887430f3c1e587f686631744116432f856e165a18cc47b08510bde1e78848848b0f2c3b24217879e19220dac4770769002e287800a80e709140398337067a2d2204bca8d065e2a3a039cb4b06622d32022cb5906622d72005c51f042e002c022851b1a6a0e3c1c682f70572218c28a81b506520e841c483e307860f2404b85870a7e057c22b83bf00e6293423e810315062a1c5428a8b1502058402883a917be0c6223ecb3f168229f45a18b3b167a))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc40941a9804201342c7816d100216343ff82a1054a06a43f282610ada153430b87f88353008423f804d0102163c0b68801059616343ff82b10352034c0f9826d05262634170852f0c32161c305854d01f6190a0d4c021009a000c2c7816d100216343ff829b05420a9411687dd02ea14bc2b982610fca0b3c3fd87eb07e209b40d4416d800605b410689e282db000c0b9816d13b90bd607b89bc852f03f44e6420d82e605a44f8414f946e082c50c40299336000c4c2898d05420a944c3826102ca31a2010c049005202042c68591009a053c2048021088a283c106898b14060e7419d88ba804315e40a782a1054a00840928261024a28046958672804301dc2c885930af216340a7840907ca13cc21483b508de08340108d2b0fbd08360018a0113c2082c5074175800605d44f189e7041a26da0bacbf10416083c4de414f80060a6c152857f045d013e00189e90412272a014c04d009e00a44c9404f809a013c50d8be1006604044e1404f809a1f544eb404d809a16140248a06809b012402689ef009e02044c5404f8af609540a78175142a0a9c15083e5067e31ac3308be70872281434583b91766094c5d4404d84aa047c0a7858f08be05a4026898b0b0215ec5078a150a420cfc36388010916198c330865b0cb2013c34784e51419013612a816908be053c14b848b0cc20134027c37d0d3101360a7825502d2117c14b848b0cc61794506804d141214543ad404d82d21404013804f134201344d6429782d2117c1998339140a280c02e837d0616283450484870cc617940138c2b13410956001804913c1053e2c08254809f070c027814e84c7137c32d4255800610cc21789e6848719c430d4181805e18aa0bbc03717c105be19083bc81ab0a8c14c822c812f207c06a40838796216a03bc097030205bc0418077059610040bb88ab04730ac41e9422b8802199a113c2d10d35088e2008404838f12341118165038d0896168854684472c640b48b3e83b709fc21241d189ba06820a0c2cf17a9020e0a08082837b0ac42fc4097837a16dc04b40ab825a2c1a04bc1d10155011604b80451521074638a875504f60b9c30d86970d221ce20dec715037a0ab405541bd81561c5413d874d0e2a0b9c30d8697037a06042dc41bd8b1e16cc3aa85f90e5506b61618112835707dc16b822a812f025c19b833d16ad06a615885ce834f0ad42ee8690830316341fe8b8c82f70ac4693417787961d020b7c3cb0e19058619a833f06762d9a0aec32d06662a6a0a8c3391539050617a82f90695038e16582e281571aec00f86fc81070f141e5873280ef0f2c3a3406b810a02ec055404b856e12cc1f88598808f0dbc22483068087127c25084d2804700bc18140038006010c2298bc0804328141d48a14801f148460a8bfb0a75000e0018021001e008c518804b1325008e22385bd13220d3c02380831469003e0108003004628c42c2800300d6124c001806b1432111c00785930b221634091842900ee1b7428d86d909620e2c3654077824616442c984470852000c512816b140a27d43558bb502a226bc4d3836301761aca035c22300d61444502406b94320a84152846b08de28e436789f48047008c024c51f0eb500a60818a1a804716f450380218006012401080771449008602480210f46000c111802900d628d450c8023080e198c5d2862513821a2451b839d0a1e202a011c16d004500a6014806b80961d92014c00f085a000c111899100522e94331848508b61b0c3188a3880430124001806b004228d2011ca050efa27d2010c023000628143be89f50d8605bc18c8003044616040108a3680d70124035858106fa291c3d180e313f2117c62e40e3986e0954524845b18b901ae024837d0206287a024c141009201ac4c58103140101ae024815d02821164007850100d6038c5d281610206285c51086250d1226f20b0c00f02ba01242808459028201ac0718ba5093a058460c8a1682c310b42c6817702c2147c40c41618a3e1b5c36a40e388b2140424e842d0446198c336848918ae05dc0c089f080d7003c21682231816263c007842d04462e94340802d12fe069c0a884db08a208140718998809305740a08459001e140424e842d044605843318661174a196433580490b020604035898f133200b4015897f02f626020c0c4e7177901ae2c08ba5001e10b4111806b037a27cc4fd802d0056267c4dc817b834e1a7a035c00f0b0215c4035812102de1164280849d0af610b40bd85210cb6147c36b417b86fe26ca024c2231316030c4f7816f00910586007842d0ec505760a08459001e1404216800304462894502899102c22f6c111802d134e069c0ae84db146e089401589c082c31164280842d04460a6c1528a1902ee1a943318ba5005a269c0d3826309b505060078501085a000c111804b144a28140b08663174a1a040168625134e27040d3868909b628dc10280e3873a038c17f84b90a3e2162041c03509ba0f9c629838880d70dfc4d54029800628941118083146e00ac0c089c0801f000c0078a3303522812007c5bd0a3a0df401481a91452290422c804b132a008c0078a29044600845218689189a2712010cb8116ee2f72007c1a90096265401182230b261644091857502de27dc23d8c371796003c11c825513b2290c01083ad0c5500a615382a10052) (ReplayFast.packedGroup 6 0xb6416a8119058a16dc08781a305260a2c37441a38b6e1c0c0878757003e1be438882ad0dde09b416f861916f207343a4801b0582108c20f84fd04260f7c1fc848e821f006c16081ac815f0f8c1c183b4803716dc0d1801b05b207aa00dc00d003602bc05281a3021604440878125002a048c16a807906e616842bf821f0a8a16043398654815f082415380af0e2208640d182930549086620b800d035a167c10c40af83460af41538125002a048c16c82d502320b740f580990526307c37386bf04ea02bc10f42bd854e08241fc81a3052a0b1416c82d505ba084c37742a7871a0822152c2d90dd1082610481e705b2068a104c00d002a01e4092812303460b1416e8119054a082410f8abb017629bc5328165015f161405742a58da21b1435e86c90dbe0abc1f782bc85370b2c16486f28427108c20f8417024e109c09187110e961c0c3ab801f09c6162c37c82ad03e609b417286190c36187c26386070bb6171c0bf86e30a0a12ac2d081bb0a5e0234109829781fe0302149c1a3058a0a6c15282970eba10040d182d505261c12152c7170d361c6a14dc3ed0e121cec14bc3fd05920a5c1e883ed0e8608ac63986ad0956172c2a482e5055a1bd214bc2c90d360f2c3a1428b85aa0b6437786f30dce0a2c2008293880a195c2e58b7285170fb4376425f870e330212ec129024630ea12ac4b3058e057a0d4c1a9051614e211dc3cb0d6908b62c5817f09c6131a106c119184906b62c782dd172902661fe81ac8123083404c809115f502661238099163108365a3809915f908260928123154a292c0b38aa283d32c1c53e81671631077e5df8324839f09b417341b983e614e20d7c2cb03531a4435085cb0bd1068e2c682c31729064e2b78c42830f007c3d2417582ba2a620b9c36d0bd105b61cc80e90771057e158849b05c9055e1aa82c309a22e44051838b148a2e720a7c31b076d050e16585e88167061404d80b315e1039e07388f681fb172406040e7879623ca068c4f509de009a061c1a3035e0aa204cc23f04762c9a048cafd047a2bd2011c43f073e008a01ec03d06ea0c3c22785a080ef01dc0af407b80ee0342033c0770825017e03b80e680bb01dc0ef405b80ee13a2029c0771a5d014603b82f2809f01dc32e404d80ee3042024c0770979011e03b8156805f01dc294402d80ee30a2014c077030d009e03b8428803b01dc00e4021806a050a000c001005a00a4010847f009a009c2c38597005e1df469f805b187900be1f3838900be31640e78c1b1a7d009e03b812508fe000c2c982a707ce164414d844f0ba209745fa802700c60e240238371037600bc61e8d3e805f147c0f440278006009c0b98296804f0bd44e84001805a0134014812500020974227802108fe161c026802d00520494000825d089e000c152829b045e01243ee83b3024a0974227806702ea0104013802f13b6082c4e8402f81fa03ec03d898c804f000c14b89e2800301dc016804900520494010847f009a000c2c983e70b220f841f2800117061174013802f009e11e42148523085605d460380410cc22f9c0298317139a01440b180c90cba26a2027c00313c6161c2e88101136d00be014800107ca0f9c00183e11706009c0268021005a012423f829b054a00bc2a683b5117a0cc42c3402f80ee00a400083e507ce000c1f08b83004e008402481250b2616444f48479085210ac189402780060e9c1d483ab13d202444e64001809a00b4024800305360a9400085d1045a1f7403b80210866013401480490b22164c092802d0002113c21485d108f2009c01783a9062500be50c82091381009e0278a22800301dc010804d005200b4092847f0b261644000844b085211e42c34001809a00842198029009211fc0138a1d1466290c22e8c070416198c33085e517ce161c09a80530002276418b83a70121009e0268021086600a4016804900ba053c0ba845d180e010433186610bca2f9c0138053005e042c4d2402f8416040c4ed802f1331017600182a50536013411780490fb900b602480290042013402e8255086600b450b8a2502e6117460386630cc217945f385d500a6040c4df89d3131e00cc017c06300f500b62c6858f005a1994500402d886605cc04c802d0186317c51b816d005e10cc2c8858d174a17942848be3026a08142a58449146612d425c8a050a3e250a061c4330b2216341f28991133218bc60382050cc62e942f2850917c6152c2248573132a0ed44cd84b9075224e2016c173013210cc0168a37018605b63318c6b0ae628e2061c3491382030c07e89d4805b016c0b98349013210cc3178c07040a198c5d28c35037216442c689c9133a152c01684491389030e064803316dd0176014868b07ca312461b40498042017419c804914050176026802100520174001833f0666030c4f2899102e60c2c519816d146a116424386630bca009c0dc89a682db1df4502405d8de2097c19c805d187a285a061c049018500a6010804d00060a9c14d82a502da02040d4820d04be00a419f898513320ce44c7844f0ba2011c1b8822d130226544bf81bb0412064c3e2425f867e2632106c33f130d00a600182a5053614bc117816d05420cfc4c2820b066600a44c883b304be260c11d87da8353008402680030b1e05b4400858d0ffe0a6c15287fb0fd60fc40d487dd045e)) (q (ReplayFast.packedGroup 6 0x2c0c07f802114e100de23780f715ee03fc0bb8a70805700b42c2846f00562c640808ad6805700b42c28125092611ac0158ae7168e05940b580f7161a2a2c57e803517c100ae0b8802d0afe1614249846b08de11a422b80d100aa2b845a28c1500d618cc0488655174a0164015807f006e2cea068c1710afe11a422b823d00d701541d48c150c6e18ec30885ef08ca10340a9852109c62d52016c1710afe1614092849308d611bc22b802d023e01540c0806b02d608f4091826518aa0344544419f8d1a3052035c18102e2047c016857f0b0a0494249806b14fa2d140b38439160e18cc5d28c1918c62cea035c181023e00b40b88585024a124c235846f08d211b462a8265024605240354181823e00b42c2812508d62d1c249846b08de05ac0c08a8a823f00b42c2849308d611bc58c811f030331541328091024501ae1d4806a823f040c537406b98aa00cc1dd8c5303ba222a016c17105da15fc2c28125092611ac23784690822115c040824704c600b410a806b165e29c458183a9023d01ae13b810314c629e410583a90a4210f40c0855914e61a1c0208681047e14ea016c46908de124c092858502e202041238263000212442088649041e33bc016821b0452067c09181ed04ee06fc55382a903a62afc0358a7084c72cb40818a76848f124c04081710afe049422b824702ca05ac131823d024600b402a80d114d500b62c284910832104420d820f043600b40f64263824a091c0b5816509260204000849108d61044536820f19de086c69d81ec848f124c0408171000215fc2c28125092211ac234841108ae098c324820f19de086c114819f048e2d8c54b8ab7055207b40df81d300d62b32123c17100aa15fc2c2846908ae30541d486370c7618442f782470ab210340a9852109c62d82123c1710752115c208846908d6124c09285850afe02041318cef033e083c114821b0002091c13381170551099e2c28125092611ac23683bb0e4a297a131c263152e059c58a426380aa0bb460a83a90c6618dc5d286110242299c5898c19061a2c3a090c12102ce2a4c54a8521087a098c2aa411f8a4210e408f843d0c6618dc32d861117e508fe1ce8c2f14e5085653d81031661083e01f841482e311b423781250b0a08fc10782db057a2cac0b88b0504ce00fc2e2819f0926000420a821b04520aa408b821485b70af4236846f024a161411f820f04ce124c000816b02ce2c4401f84150b8a086c69d8bc8857b11b423781250b0a08fc1078267092600042358a8f14ea2a7c0b2823d14d2048c01f84150b8a2e2c5e4420f841e2a02133c23f0afe1614092849308d611bc23682bd165629d459a8b3715b605c41338b0518c62cca15ec46d024a161411f82bd02d6040452b42bd951e03fc5754261853a2e5a11fc49301010856236846b08de2cdc5958af904ca08fc091420f967a05ac58e41e98c4219041834125892611ac234812519822002092c4930ff61fac09287ff0a7e04a61588220824b049408ec47f0afe0472092c4930b66200416587fb080215fc33d867d0c82172c64581950fea2e443e44123892611ac2348123198223a2091c4910926239c46c847f0b4615fc47285b90802048c4708b9110620abc11083ed11c5048e64586510b8e04766a182f8816b12c405a40d1875230e460a407b893e118a02fc20f04290036006805e80ef00340684067801a01da02ec00d00f5016e006806680a7003402e4051801a016a027c00d00a501260068050808f0034027402f801a0122016c00d008d009e006802e803b0034016401b801a009a00ac01d001b04a408e8123024a006c006801500f2161410f412985b6049409482ff04c20af40f442ff83d20b5415e42db8036049408e81230af2071a0f4c00d002a047400d807903d10af608e827f04ee1c0214dc0f701fe2972099c5651981049e1688132823b1b3436840b587ee057a00dc11d003613b4092812705b202d212ec2b107e2076e2598b7c8037006c2dc858f023a0b6c0ed81ee823b04740f641db857e2e5208ec5b503ce006c08e871b0de61d7c14d8bc70c361a5c15e872f07ee19d40af852f09560bfc085825d0605047600d81e7024e048c08e86b10e321b1415f82bd0e0e0fdc388822300de19442ed85030181047600d81e7023a1b6c3a882bd0e5a0fbc0ed8222823b079c14d811d057b028c26482fe823b119c30d86970c322de415881e709fe064408e83010dd61c9c36486af07e2031c35382bd02be1184290843509ca19a425d4301857e119c31086410c361a5c094812307ee204c0af852f09560bfc085823504460c0437c430788020fc420243038dfe1a443a143018d221cd217fc12702460afc0dd423b87e2057a00dc01b04761ada0f4c125024607a212dc7990f1e08643c441b5986e06d212bc25b04ae0aa20fec1fd162d07960f28b9285f30b0c20e42f5982600aa179c2b70cee1662169c50f0b710af620082cb04fe11d202fc05f190d0a9e18d8c308187000c061415d866a0572152c2710b2906ae14081aa8043111c0104293858e0e420cbc2b3032d092e166824a8517162c263404785a6011a136c2c916e101de02d807684330ab42a94213856e326a034c0b700d108261618b9109a2028c2d68689193906b62c6859c821f14040af401b8b1a006c160810f1729068e2008c72821f) (q (ReplayFast.packedGroup 6 0x52c00f88cd056609ec173861f0b8e176c30d86130bee01944a88961079a0e2c49b4065812a12d41b48c9102a602f4060826d011e06642828507087e01b405684e10bae122a016c063103e083c016885f12f209341f68962805b052c0498063103e083c01680cd07fa1634643835501720fa4067852505f212ac0b2840105960d1426e8d3d00ca0e2c36940cd82ee07a40ca861916f20f2c4b3822b113100b6016885f12f2067c4a9402d819a0abc061802d07da251a066c84d10c2008c32b85cb05ce09fc3e640c3855e0fbc04a84b5019a322c1eb836b0c8a172c2ff80c2819b0abc32786570bee172c061c0b3051a0652059c095096a066a031c093018608241fe818700c6014e16082d9030a074c2c680b30172321c0068257013e078c01e809900a600fc0928543099a1152031c18505b206b41fe858d0172321c06680f30406018c29581e306f60fa20c3c2d9030a0b042c6854902b61334260801b05b2061405c8c8700a609440c34181899a130400d40c38126052c0f680c3123625cc44e801f119a0b2413d85e90c3e171c0ab8951041e25dc271850509560be42c0803d12c22cec06b836315c2042c55440c3841e060404983fd05820854114821b05aa0a040fb85450186152210ac1e90126085444f822f10da0ab411083ef02ae2242117c5451722224401186570b960b9c13f87d6842b024c1178157042908be04983fd0a9212ac0d181648187030c1174181812616cc0c0421b83d225e44678401055a0f4c1f7815712a5085610a821b0bd108564688215118508a64bc88f516e618840ab86410046254a10dc61907962de41158966842b0fbc113418183020fbc0ab8906841f16cc04941e9859607a2016c22112a90016002802c84170fc42028ba10c1107fe3098366838714ec34181c283a716440ff402d805a103a0e1c02d0bc1001601680048353138c25886790a0a0a1c1428b7e832f05fc109415380e2030209ac2b71979024e04981350295043e34b85890bce043c5f5413592ea246c00f88cd04f606a44b0410f87aa065a049c80f103e024c2da82148127203c40f810f02960fc4126804b12f232a44a9812b02a5012e1f8855700d6097402584b3051a09fc13d869d0bf6171c23980c50a0e024c219813508b20f3c342415387e209340a983f10aae097416482c709ba070c44f410f903e203c0e9810f042a3394095884c821f0ac41f8810f041e0ac42fc80d10d42172c173827f1021043e1588ce51966217c4198629058e043c33c41d383a6082a10ac0d102c9082e1e583cf128e0e2c49641d385620fc40e9820b041f08844bc420b87e212c4068815f03d30b2444f41d382a60ac41f884b116fa057c26e82c9058e070e660856710e906fe0518d10834b0d74127419f87de09320c3c781171603ca0c0c91f10fe089c48e4177879621520b8c4dd16f905ae037812d14c905961e5896682a70f2c4b1414b979a1eda09fc2cb16ea199a068c1e908cd02462b4855f0035021626685a0805b00b438986b90e6e04fc3a985b30eb20b2c1e6872101221bec156827b01ae0bac17882ef05c6186c309864707161ca406883a5010a0d9209fc02d0e6e007c37d812384f606a208fc4030ab903fe00e811a80b3097c640402d80b20f2c01680d1079e0e2c38f402d824610042c582cb07a61014144802c80b301641e5874480b301642d980fe805b00b432741038586047c52281030131049e04e80a100290496221844105f103fe1e5873e80d712cc179405980b20f2c3a283cb0e160f2c1e28731079616d439e806b05620b742c783f10aca330426e8b7d04ba12ac37080ff0e45048e1e5870a80b30f2c1f88401080a195c2e58058824305fc093411f808217442e982f882070dd417c40ff814616b415f83fb06aa34141f483770a6206ec1cc804101de00a207bc6230c1103d61cc80e901b217aa068c0d10e6e0fcc39440d187da0fbc391403d85860ff401e8099008231ec187844b05f1024600f86b8810b12ac29782f880d70bac17782b107ee01aa03fc1f7029501ae258813f0bf1017e2b28c0e80b3119c38540558216181406e4037808e046a01ac01f0f7900b617782f107b500ae25f801a80470fbc1114021830e22fa007c02b005a05c4176857f0b0a0494249846b08de11a42088457001e008401b8b2f16ca2d8402a83a9182a18cc31b8ba50c2200d4589802302422fbc5ad403580aa305431a82370c922ad401a80ff152900d602a803518a62b2c0e18085015900de09285850afe00b4015800f02020086235846f15da2b74579816502d608f456a8a590246008407a81a50c7d003e01681710b0a0494249846b08de104422b8037001e2fbc02c8ad914a6059c6318ad280b3016456f816b14b5016602c80550752148411e819e801f00dc01681710b0a0494249846b08de02040078ad900b3040c527400f80aa01641ce800f04fa2bbc5298c151826306202cca5502d62ba2007c05500b205ac52d800f14a901665778ae9001f10ec0074037820205c401b805508ae0bb42bf8585024a124c248846b08d2104402c8bef00be0ea42908c150c6618dc07f86110242155453385a317760d345c885b880bf104423584930b0a2fbc07f8a9680b3020402a80ff152e2a3417a8c14806f1614249846b08de04045988521006e2ca42e1805f040a) (ReplayFast.packedGroup 6 0xc0f341a5905a08820d0c083079632a44b8417781aa05da0cec06302162c5a0c2cac3158e2b14216831281772a0405d8aac83032b1454180bb155d05de2c783e8825f046c07480ff06ba04ba0b9c35b091d058e1e5894e82b7096406a83b481d703ac0fe413b95c62b5c29e8ae482730f2c4984131975230041dd412582c60de41da40d587ca158415440c987e20fbc44a40918b0e11442f88586811f0e3c4a24085858e0b243bc407f8ade016202ecc63036d00a616085430109005e16084930afe06042d0400f98c6174c0dd40038006017400b800f0b6a16b41c9400f8aca003c1d7858f19820e0c5db400f8b6a15942e083b5001e028c1c9400f81920b74660800f09ea01041c980291a0d005e18d856505ba005a02ec0030aca016200bc0f100da05b415f83b5184e0f740898115025e036c2e081b90406005a02ac201162d003e047804e8007003c01b800f02e6000c02e805480cb15a4092405d807a01943d3840100ba19fc310405d80ba0682032c3fd0a92120426684c1042e06040488493063a0d441dd81e91785017626e85b7059601742718065030a321c05c82d901d203bc0f181ad00a6080c20d862c80cb0b2c2f4877680bb17a43c54055801e224a001c00f0006085a021c28100fd000e007803700ba000c007889300aa010c2dc849908ce186c34b86a70a5e018614185868087003c44982cb0802018402a4003801e0154449800300ca010a001c00f00aa224c001806585961004030c54d0c2901561e587b28087010c03682bf00aa192c089404382da0afc08d83bb033a010c14f831f00c6044c045805a80bb03c4153400381ea0afc08c81150776010c03080630226000c2dc404387ba0ee201bc3cb0f6900be0fb82688053133c261801a802f33f40c4400f8052028c00780f5019604c401b85ad07f60afc240802f02360a7c09d8bb100b6010c18f8327185e005c261835706ed010e014800f014600bc07a80cb0262046c15f803702760a841fd835507160fa46178d07098602441dd402f801e00a406580f5009100a600780f500ca010c088810b0136027c00a8049038212042a484cd0982060404883270775000e06d82bf00c20c74014815b000600bc0dd4043857e010c007806502ee03d402e80d50272012202ec2bf02260f741dc83b707be046c14e829f01160694191805c834b0afc09c85370aee08d2033c5730af608c2021c00f01ea036c02480428007000c5e8404380ca003c07a80db006e05dc15f811b053e04ec18781a500ba019c19183b70cbe010c5c241a5811606741af809082770a7c09d84c503da06ca0bbc3fd0a92130426680910902060404c80db0a8a163407a8177033a0c9c236805b0052161c106808a80cb003c07a80ef022e04540368065057e015408983df025e04e406a414785960b441e440d58b72145c151856301a904be077801d0052022a02ac0db00a901b604d81a480cb0ff42a484c1099a024424081810a8a163404c80db00b600a40458c25184e11b42c3400f801e16b40518065025e05ba032c00f0b5a028c0748065026200fc0a3405581de03a4036400f80aa003c2dc838f037d061e0248399030d070608d829d162e005419183b705a6197a0dccbc500660d420c4c493092e006a066c0810dca0e82007c00f057e05dc1918321024a05b41dc81b9072e060417c85430036027c0c480cd013104962af85730351003e07480ef037207a408b80f100aa00f42db82bf038217041018cfd079e0f2c49a896f06a2003c092801a83830c6c0dfc3cf079624d201bc2d9006d05de1dd85c10ae615a40d4405580aa05ce0ab816f871a16e20a3c5b90cca06fa098c0ef022a00740148bb0825f2e44268857302da0ee45e28d0680cb16b426880a307f603a45e28b9e80ab10042c5805507aa0fb41f788df0cde230416582ad04f617a42ae861909ba019406f80f1022e045447581f30432183c0a3817d0382078c44740658802321c447813f0b6e252a02ac05500ca03c40b7817302ee04bc3268b790456074409888b483a30e3c23e41a5813e00720b7cd370b71019602a8065023605cc16281ff02dd01966438055014e06940bb812f0c9a193c3288b790d2e176c1158065071e02fc03780710fd5019603289270d2224520d2c05502e504c6098892680ab0afc2c683fd007a16dc02a80e901de06e404f81e9013200fc64e84cd09822efc1c9860d041101562db805502360b14241816f880206940bb864d16f216a40b785a6834b0edc0e8865e80ab16dc64381ed07fa0afc10783970732012404f809900aa00fc0c48c9d099a0692107c58d030d08262e0801a83ff0c6c23e41a5834a006a0f4c09f03a700cc04c41b981ba005404d80988353060417c41a58ad20c841dd418798960eda0b9c173030d067e32f83b680c7026c031416f8a9a13741de40678902019c2b484eb02dd019e0178067092a0ca2097c66f110a21ac097887c83330ac41f782c9178e0f4c30d83d703fd061e33783cb025223220b9c66f059605cc1114177804605961e589048263039c0568914825f1a445d0822281e70c6c1a840cd807e06ea056c2710371023e02480ef00db007401481a480cb22b445a88b7035221aa009c013000e0372016c02d0b6e024a031c09f002900160978131000900b6016806310ba25cc10789771236)))) (q (q (ReplayFast.packedGroup 6 0x23c0088003012d0046011800b0b6616d400883fb06aa0aec2c781ab05021d3c066852519f22ff42968d0480230d542c783fb07d2032c15d82dd03f20aa40088c81009e022406c80668023033c00884210735002e005838b08f900be047802f1005046626e8049064234f2017c02f0b6e04641e58914805f05bc011402585ba321427b856f01e200940174119844e068c1f584ab0a91023e047811d0045023e0418119011e04f40a085b30796232a0a0c401044e04fc1f682af105104f601183f90a9212ac0d180230b6603261c581be811f0464094813d01921ddc04780830ed5023e1f88557011e0212064c3f10592155c1e280c9027104f6041813d023204a402583cb103904f608c81290096008c1648bd901920f3c1e5812d8716210a094c023079e0f2c1c58932824b0e2c498408f8086023a08cc0fb023104761c581368233008c1c5813081f70e3401140f98af23302076c29b15a203ec52840d583e60352073c7e103e61f9a071c0a700f903160bf812518de031206ac27b171e17a201dc2c307fa2a8401d40d1825a2c2a066c2d70ad5031e25c860916f61a72061c095096a13c41e88178813f045c06a409382c205d2033c0671981023e1e28092800f0024003809f0121020e1e280c880f30f140164023878a00b4005c00b16d6020c011800b028a030c047858d07fa01e415781630802000c1e983ed11d6212c0ca82750c32157464380b916f21374063854d03bd023e0118083028a030c0018129019a19bc1e98401011d0336011838f01a1030e16582c711dd02f612481e2811f257c3d5885300962572041c02302c901e6001813c806f015c03c40238016008c00185b5190e064c62180b9076206d40f781e0804702f4011808f010600dc0618118811f02f41f784010596101432b85cb032a051405e83ef0802101432b85cb00462dcc0018401080a195c2e5818d011e050c32885c70a9a039c412854505ce04742ad408f859610045b980e2804716dc06680bd0006002c300802301da32a447e82c7011d03b60118003071e0bda011c0bd07de093405e80230cae172c1f782cb0802002c0018601071e038c0bd83cf108d038e11c8836819b02f400585b70006180406687750f821e4c25c83c2819b17d41f78401080a193c32b86970b960334071860904ea1e4205ec803001603e40c080ed012a0fbc011864f0ca2184c2ed85c7192202f43f840ed83020fbc3cf879b080212d4202864f0c2618043c68141059e1374076854d0172123c3cb835307c60d9417e8c0f0f2903e62db80f8827702e4190838881f3060407c8401041604ea07cc9290f3e025407c41458c02002a041c003010502f625a836b017a14141a980a709ba123a09ec3cb109504e61e5876e81f30fbc07c40eb81e203ac0274137879e0f2c4444131879e04e2094c2af05622142068c3cf10690326001802c81770b2416587868017051405d800300160324068815b026204a444b8ca9104504c63b5877f026e1e1a068c0c9112a1e1441080c3049a229c2da88a8801702ec005815b026203440b141318176002c0ad80d10592000c0988ca9010504c60988774801702ec001814502b6002c021866f034a1ee208cc3cb12dd040611a84ab194102ee0a286a3017621ec44280030ef6206c08080f98416182425c83d701f102ee0a286a30006056c05d8401044e101408c864f0ca21a5c2ed838f027a0604105832f120a14d400580431159060600183cb107104f6486879d107e04f4481415b801601fe078807e82770f2c48b41198d46046409d879b1672249a05dc0bb0f3d051600580f10ada16dc63f8392827b02540a9413b921e089c48541378802082a098c4b9047504961648194823320f4113884081ef0ac407b408f8b6a257c43488fd055e025413a82df0c3e176c0a9808e8203206c04a887a819b06ec3b940bb9252221c4208b39121d024602d80988077051401f803b0131015e01881d28017002c1c7800b0122015c05b80b10636045408c82bb01ea016c1db81b718fe013c1ee8573026e044a02bc00b0122015c18d83b718fe32040cf83dd0ae616e423881fa80af0244005831b0902000c08b80bb0a8a0be4066803d00f6135c0c4813d00ae0d4205dc0ef012203d415d800b06360cac24081ad00060e9c2dc84d90aca017c09981d700ee0f7421584970b5609ac1ac835105f60d3410f8185048a040408580bb06260602080c113027602340808131024a0b9a098c7ed0fe62ce43e941258c3e176c14b41018f961f0c3e381990fa1002e04883930102002a048c1a1000602442db82c30726040408a8119076e31fc06a85731996128c17c41018b6e0e4c2d98101033e31fc354850b0ae60be2080c2c30b1a045c07480ef02b60404004818f094e12942474101802a03740438098819b0ff42d985b70b1a15ec2c081df0a820be2048c1a1035a03341c785b90b820cac2da85650266075c02c807717fe03bc2158497050602442c381c7089e0c5460f813b02022c6459f853d167903360d081ad0726146c0928115016e06dc09880cc824b06841c9851b0a1e06b41c4865f03660edc09280cc837705ec3b641b78af60eea0d9c57b184d068618d8ba9035a0e4c28d80cd06360e4c2db837d0266085c135831b000619bc23e83bf105a0b8c3108641080a10040d08162835b) (ReplayFast.packedGroup 6 0xfd40e040118b6a003a003c00f0b6a001c05880b7002203d403180908023001c05b80b1001e339401280050036016c04281db025a16b405a81d2800f006c0ed800f19ca006c0f0802503c60b3464082dd000a01b409780cb000e074c05a812c801f003c6438601002203bc00d81d501f6078c0e9827503ee162c011801f011a01b40b082af006a076c17184b50c3617dc0cd828f052207bc1494035801e006c0ea801103a618040f1827503ee321c0778023003e01b40b080350b6e04b201ac2af04860b8a00fc01b03a60aec089809907d6007c15882e30c361a5c2cc8609095607f40f281608047042c1ca805a801f006c00781e103aa120401183fd013215142a4808d095609b40b081a9036201b419081b70465008e0f0800f0382075415d804303c602ec07d801f02f60ac41fa86190c361a5c2cc80350226023402b8161004608b41c681da80af03d402185ad00c634b40fe8cdf00d100d600f81c107ea0754158804303c605ec30d86970b3209d430f85f303c20fec08881d303fa03dc1c78161011e04dc080814900ea30ca007c04303c6075413a80fb03c2003c1fe85b70a92076c2558182801f036c0e082bb0086078c00f817b05620fd430c861b0d2e1664255803503b607f4271822d07f60e2c145816102fa028c0078b9e806b07041c7802b879a023a006c4cb0055002604a84b90bfa065a002c0050b6a0652002c005026607341c08c84800b0754002815d09fe003400d8175001216e41c9801780ca0ff463f831b01d201b42e08099002e02aa006c157034206e400d80ad02e900160ea801b02ea0acc006811d0372001409580c3033e0e2c1e68198800b075400d817509fe00342dc8005039a0474152802d0372035c013819f012a12d41378140801b00140ea801b02ea0734004c1e7015a06e2002c4ff000a16e403f8096800b075400d8175032213fc01d85b3023a0024002800d03d604ac27180d1028100360c88c87017200340f781dc801b072c12985ed0281001600482c30b1a0b541548005190e02e412b8260800b0b0c16a858d055207c400485b3023a162c0ea801b02ea0acc0c884ff03d604ac0bf84e305a2282c0718004801316cc08e858b0586163416a81d5003605d4159819109ba002405380b9011204ac154817f05a204840f883d900f9002627f819103de0b5408d84dd03aa064400d803b000a00240c5800d00ae050401a8b9a8013129400440058b660474642802d08060b5408d819103aa006c01d82c30b1a05d415981a304ae0aa412c81d903e204ac11282d10242041c0848a1113be0e8c054854f0aa212bc002400983222ff40c780990012300a0afc3c10371040615c867502be14bc08040dd8732037202ec7a100b904d60b78165026a05e205ec17d051e02f20e8c1df03a202b406741ff839e0f340dd41fd83b604b425881d283f7066403c813104e6073a073c2b10b99000e00180e68043000c01041f98006096a0aac00302a907de00184fa82b3000c0ac41e9800632fa0f3c003174d078e001878e83c3000c3c141df8006228a0edc0030f75075e001897a83ab000c3cc41d380061ea20e8c00310ed073e00188e4839b000c46e41c7800624ba0e0c0030f5d06fe00189488377000c47841b98006244a0dac003113506ce001896a835b000c4b641ab800624da0d2c0031235068e001870e8343000c491419f800624220ccc0031201065600189208327000c37b418d800620aa0c2c00311890606001878882f3000c4634175800622ca0b7c00311a5059600188d482c7000c46b416180061dc20aec0031075056e001885682a3000c3f0414780061f620a2c0030f9d050e00187e68283000c3f7413f8006205209ec003102d04ee00188088273000c402413780061d9a098c0030ff504b600187bc8257000c4404129800625a2092c003127d047600189248233000c4ad40fb80061efa075c00311490326001893c818f000c4a0408f80061e92041c003117d01e6001888c80d7000c422404b8006012a026c00311ae07544be404b848220aa01ac0031076194c459402f8006180a014c0031202211445f808f0ff5008e00187990f52031c3b8401f800600d200dc003003d002e014801a8007000c017802307960f3c1c588ba8007002c156827b00460fec001804b0802157426e8079190e02e41c58d3d00022efa013c2d9058616341fd83550716321c070814d07d2040c07780270a4e049c1cb8d0708920132001c023071604dc011838d0046012c001838b080211f407581308097012c06480228097012c001812b0045012e2da8083001603ec03583cb00460f3c096804b024901ae07d8083001609ec1e583f1027201ac3d840fb8b6604a2005c00b103d03ae156813e81c313e409d40d985aa03aa067c00310dd02ae0dc80dc80a7055c02940938a6a204a047c2790155019e0e682e9039d011e049816102ba0542017c023078a0814001802d00230b6407a80cb008e038407f400381f60044047886b005e207c4418003026616cc40d85b109ba221441781da805f221c01180791106100400184810086206c0a384a9110a0fe42a480cb01ea12ac26584bf068a046400d401181060044047802f0b66209c60688b707e216d445a84a909660ffc5be88b109ba04ca017c08f002222e407d88b5044e0fb44574011805e)) (q (ReplayFast.packedGroup 6 0x7bc00581ed05ce00746438ce50c3a023406f85b90bc6004a001c00f002a05040a881390286000c17382ad058e186405a813f003e07bc0f6800719ca04f2003c0e5000d007e5bc8141058e003c4ff89fd0002135401681471a8216cc09e401d81fa0b9a002c3c70009006e13f8342803304ec0918150802f006c008c0010022052a002c1990042005c0638005039e019c00081aa800b023c00d8017004a0084047801b002e031c16585e90c322de400785b9000a00b46a0807900a601ac01d81ef026202040b540178b6604940108123038d005600a827f04fa05d200ac14104f60542009ca61013100461e081c0801f001401683c10251003659e83ab15f5002e0dc83c100020692004c001005a0f040d94007805a000600085b70009000600285b5071e0034007800700020b6464380b90c020e3469b84ed01be008c038808105060564529800902ea035c0dc4009805e07dc16f86190c36182c2fb81ff079a02f40d981bf0426056a000c0050b6a0e3c007800700160004008802300120df400583dd000a0e3c00383b701e201b4289850d00ba00a2008c0050002002c2da838f001a003c003802300120afc008811301b20c24036809b0026005c0a683e9002a0e5c1918051092a00a200bc3e307060eda009c00d057e044c15083e700310006002838f002e00040094019801a004403685af009d005e00380050b6a0e3c0118017079a05e200bc007000a16d41c780230032002c00285b5003e0fac00b81bf0126046200bc007001e00142da838f0046007c13d82ad00e20fac1ef801d079a06d40d685cd10262f1c2ef80170a5e186430f80a702a618f4642838906c606ec18881f30682092c23f854d00c1007e00380050b6a0e3c01183cd0371007600e812b05a20472004c0430012007616582c901d5004e00580050b6a0e3c007800700260fa400e802701e2008c02181e90013007c0b280cf02f20614004818c803f010c13d801e804f002c00780050b6a0e3c003802b011a008c021802702a500ae007800b000a16d41c7800d000e044c14a811b014e008c0388043004e02fa00ec35d001a0afc0088113003a0edc1918385033a0a7407f402981020112009c00d07c60e6400982bf0022044c0248b6d00c5004e007800b000e00142da838f004601c40218027017e029c32f83af0025009e01780178bb6187c2ec869705ca0b2c02640138016003c00380050b6a0e3c0118043005e01c4006837f190a046c0f482950226023406085db0c3e0b92008c2bf040d002e1c68005802e002c2dc8b6b000a163c0998565000e01fc02c80af03d2004400983af07d20fec0138bc70c361a5c0148179079a0082014c27b034e04a429981be804f049400cc3cd0365004e00585b90aca0164077800716d601fc008800503d204cc057816d09ba00342e083b500ee0f7400982ab05320afc00c8127022a0b94045861b0c3e007434b85c7060a012c683813502fe12ac087850503ad00661c98017801616e409984ef16d600142b282dd001a001c1d3832b06360e2c63f805f0b82309c078869507ba01dc0c481e9002210ac00982ab057e0b9426c815503d6186c5a88b4f16421a5c189804b02d20312009c0f105ba05dc089806d17f9002e00680070b1a0b0c04c800b05b2321c30080e900da009c01e80130636170410182a903ea021c0c480a5006203ca009c00b000e180401383928017003404c83fd0b1a002c1aa809d0142053400e812706460dcc17c85730775002e00583930ad2106400680990586001c00b8c7f181e2fdc078809e8017003404c82c30b1a001c00583930636005c2e0821d03d6004c0788117022a080c1548bf717fa05ca009c03701d9002e006809907fa03a42d7805500320d6c005400d801a0b5400382830025007e021802f05be186c2fb83cd036606d40df819702b5004e00682d905aa00a45d4800f000e004c00f8c351792056453e807103f500a600680290af20712014c0070026007c61a800d05aa0b7416c80d3005216e41c685bf006a16e428f80728053003408b800d003e040c16c80070b6e0edc0db80dd006600fc1c9815703d600a200fc00d000e0c6c08b83b707760e642bc80aa801b007c0198041001a0c6c1c780f30b82125c0c4857f0af231fc03285b900ee03e2006c047000e00342da8024801b011c0cc800700560324173861f0b8e020c0e38123024a16cc0638001003e00e4020839300ae0d545ce85c10956003428280e109c601e2023c01f008200cc195800100b6015c023405b8656000400f80410066015c00785790b0a0eec078805a80cb045403d82f880b701c40ac8a8f065a2a3202bc37f023604345df4045850605640224043834204ac0dc819f0012057201ac0830332071c0e78873024a0ab429a80d48057020c13d8198805301cc0144023810606640e38023018d00960418199038e031c2db8023835e049200fc0070b4a03fc086800701ba300c0a78001030d00460e881b4801f0754007812d000e060409181c0801f001c0c081d504f60ab42d980fb059607040078c8703c20b8430c8b79005616dc63f81db0a9a2ae2007c007030203c40f181f301be070406b81d50b6603ec16582ad04f617a40fc861b0c3a181c2f18211020a059c09b4007801e16cc0088007001e0094002801b03c6076c096816104aa) (q (ReplayFast.packedGroup 3 0x6f415f800907fa0032009c1930b6e16d40b2816307ee0ac416586170a9e154408f881301ce127425b83c10385001e0168007078206fa003c02d000e002c0168003002a003c00985b90012033425883f7056a05c2009c2d505860ff40af800d802201bc17385df003a1874053808d0bc6044c0698cb70035002e016800305aa004400a814102a204e4156800b001e0b9c30c861b16f217dc34b81bd027e16cc09e8d410806051c2ae80b900a613740a281ef039202ca005c00b0b6e04fa005c0190281000e0008003005a001e1c78004800700541418011000601bc000802d0726001c53e834718a20032003c01100de) (ReplayFast.packedGroup 1 0x30002001401640038716005c0008011001601bc016800305aa00540038175030a004c00782e7003a186c04a8697031a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20172 : (runProg 6 (evenMask 217) (s20172,get4 s20172 0) p20172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h64 h72 h76 h80 h84 h96 h103 h104 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s20172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5381 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1299 93),(R Z6452 u24 24),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2385 45),Z3536⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5537 u96 96) u112 112),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u124 Z1443 124),(R Z6820 u24 24),(R u124 Z1443 124),(R u124 Z1443 124)⟩,Z2635,Z3843⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z5712 u96 96) u112 112),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1735,(R Z7489 u24 24),Z1735,Z1735⟩,Z2841,(R Z4470 u96 96)⟩,⟨⟨(R u29 Z1050 29),Z5964,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u104 (R u103 Z2013 103) 104),(R u128 (R u124 Z3091 124) 128),(R (R Z4819 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5429,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1344,Z6524,Z1344,Z1344⟩,(R u113 Z2515 113),Z3618⟩,⟨⟨(R u78 Z291 78),(R Z5577 u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1492 93),Z6876,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2713 113),Z3879⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5743 u96 96) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1808 103),(R Z7573 u24 24),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2895 49),(R Z4571 u112 112)⟩,⟨⟨Z1127,(R Z6056 u24 24),Z1127,Z1127⟩,(R u44 Z2152 44),Z3209,(R (R Z4861 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5463 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1374,Z6676,Z1374,Z1374⟩,(R u113 Z2549 113),Z3675⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z5618 u106 106),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1535 93),(R Z7107 u24 24),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2769,(R Z4262 u84 84)⟩,⟨⟨(R Z932 u84 84),(R Z5782 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1841 u40 40),(R Z7638 u24 24),(R Z1841 u40 40),(R Z1841 u40 40)⟩,Z2979,(R Z4668 u106 106)⟩,⟨⟨Z1161,Z6200,Z1161,Z1161⟩,(R u44 (R u12 Z2246 12) 44),Z3325,(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5498,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1408,Z6777,Z1408,Z1408⟩,(R u49 Z2586 49),Z3793⟩,⟨⟨(R u12 Z515 12),Z5663,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7227 u24 24),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2792,(R Z4343 u106 106)⟩,⟨⟨(R Z986 u84 84),(R (R Z5838 u106 106) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1924,Z7727,Z1924,Z1924⟩,(R u124 Z3029 124),(R (R Z4785 u72 72) u84 84)⟩,⟨⟨Z1199,(R Z6356 u24 24),Z1199,Z1199⟩,(R u109 Z2316 109),Z3403,(R (R Z5347 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5398 u84 84) u106 106) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1321,(R Z6476 u24 24),Z1321,Z1321⟩,(R u49 Z2492 49),Z3566⟩,⟨⟨(R u65 Z232 65),(R Z5544 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1471 29),(R Z6826 u24 24),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2651,Z3854⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5720 u96 96) u112 112),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1760 u106 106),(R Z7506 u24 24),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u128 Z2868 128),(R (R Z4526 u96 96) u106 106)⟩,⟨⟨(R u93 Z1077 93),(R Z5981 u24 24),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R u103 Z2029 103) u111 111),(R u45 (R u29 Z3115 29) 45),(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5436 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1350,Z6552,Z1350,Z1350⟩,(R u113 Z2521 113),Z3633⟩,⟨⟨Z306,Z5586,Z306,Z306⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6971 u24 24),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,Z2731,Z3884⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5752 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,Z7578,Z1815,Z1815⟩,(R u113 Z2934 113),(R Z4603 u112 112)⟩,⟨⟨Z1134,Z6116,Z1134,Z1134⟩,(R u44 Z2197 44),(R Z3235 u64 64),(R (R Z4871 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1381,Z6696,Z1381,Z1381⟩,(R u113 Z2553 113),Z3735⟩,⟨⟨(R u65 Z434 65),(R Z5636 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1555 29),Z7118,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2776,(R Z4278 u84 84)⟩,⟨⟨Z941,(R (R Z5797 u106 106) u112 112),Z941,Z941⟩,⟨Z1854,(R Z7643 u24 24),Z1854,Z1854⟩,Z2990,(R Z4674 u112 112)⟩,⟨⟨(R Z1172 u24 24),Z6224,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u44 Z2253 44),Z3337,(R Z5317 u84 84)⟩⟩,⟨⟨⟨Z139,Z5508,Z139,Z139⟩,⟨Z1412,Z6797,Z1412,Z1412⟩,(R u113 Z2602 113),Z3810⟩,⟨⟨(R u79 Z551 79),Z5671,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7238,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u103 Z2816 103),(R Z4378 u96 96)⟩,⟨⟨Z993,(R (R Z5843 u106 106) u112 112),Z993,Z993⟩,⟨(R Z1947 u40 40),Z7761,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u124 Z3033 124),(R (R Z4797 u72 72) u84 84)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),Z6396,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3496,(R Z5361 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5407 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1328,(R Z6485 u24 24),Z1328,Z1328⟩,(R u113 Z2506 113),Z3591⟩,⟨⟨Z251,Z5553,Z251,Z251⟩,⟨(R u29 Z1480 29),Z6833,(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u124 Z2659 124),Z3866⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z5732 u96 96) u106 106),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1765,Z7513,Z1765,Z1765⟩,(R u128 Z2875 128),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨Z1095,Z5996,Z1095,Z1095⟩,(R u104 Z2068 104),(R u109 (R u93 Z3150 93) 109),(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5444,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1356,Z6580,Z1356,Z1356⟩,(R u49 Z2525 49),Z3642⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z5602 u96 96),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u29 Z1504 29),(R Z6978 u24 24),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2748,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z901,(R Z5770 u106 106),Z901,Z901⟩,⟨Z1822,Z7586,Z1822,Z1822⟩,Z2952,(R Z4651 u106 106)⟩,⟨⟨Z1140,Z6160,Z1140,Z1140⟩,Z2231,(R Z3263 u111 111),(R (R Z4885 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5479,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1391,(R Z6752 u24 24),Z1391,Z1391⟩,(R u113 Z2557 113),Z3761⟩,⟨⟨(R Z455 u77 77),Z5642,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1568 29),(R Z7176 u24 24),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2780,(R (R Z4294 u84 84) u112 112)⟩,⟨⟨Z960,(R Z5802 u112 112),Z960,Z960⟩,⟨(R Z1868 u108 108),(R Z7673 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3016,(R Z4702 u112 112)⟩,⟨⟨Z1181,Z6252,Z1181,Z1181⟩,(R u45 Z2297 45),Z3357,(R Z5325 u84 84)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5521 u96 96),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u12 Z1416 12),Z6807,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2612 113),Z3826⟩,⟨⟨(R u79 Z557 79),(R (R Z5688 u106 106) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7285,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2828,(R Z4404 u112 112)⟩,⟨⟨Z1003,(R Z5852 u106 106),Z1003,Z1003⟩,⟨(R u104 Z1963 104),Z7846,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3051,(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z1254,Z6408,Z1254,Z1254⟩,(R u45 Z2332 45),Z3510,(R (R Z5369 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5413 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1337,Z6500,Z1337,Z1337⟩,(R u113 Z2511 113),Z3614⟩,⟨⟨(R Z269 u14 14),(R Z5566 u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1486 93),Z6839,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u124 Z2671 124),Z3875⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z5737 u96 96) u106 106),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R Z1791 u39 39),(R Z7567 u24 24),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u104 Z2882 104),(R Z4546 u96 96)⟩,⟨⟨(R Z1118 u24 24),Z6020,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u109 Z2122 109),(R Z3182 u64 64),(R (R (R Z4854 u72 72) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5457 u96 96) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1360,Z6596,Z1360,Z1360⟩,(R u49 Z2529 49),Z3649⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z5607 u96 96),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 Z1531 93),Z7029,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2754,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z926,Z5777,Z926,Z926⟩,⟨(R u44 Z1832 44),Z7625,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z2969 u60 60),(R (R Z4656 u106 106) u112 112)⟩,⟨⟨Z1145,Z6184,Z1145,Z1145⟩,(R (R Z2238 u108 108) u111 111),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R Z4893 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5490 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1402,Z6761,Z1402,Z1402⟩,(R u49 Z2576 49),Z3765⟩,⟨⟨(R u78 Z491 78),(R Z5653 u96 96),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z7216,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,Z2784,(R Z4300 u84 84)⟩,⟨⟨Z981,(R Z5809 u112 112),Z981,Z981⟩,⟨(R u109 Z1906 109),Z7691,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3023 u60 60),(R Z4707 u112 112)⟩,⟨⟨Z1195,Z6276,Z1195,Z1195⟩,(R u45 Z2305 45),Z3393,(R (R Z5335 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5531,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1424,Z6815,Z1424,Z1424⟩,(R u113 Z2616 113),Z3830⟩,⟨⟨(R u12 Z573 12),(R Z5700 u112 112),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7323,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u103 Z2832 103),(R Z4450 u112 112)⟩,⟨⟨(R Z1010 u24 24),Z5859,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u104 (R u103 Z2004 103) 104),(R u128 (R u124 Z3083 124) 128),(R Z4814 u72 72)⟩,⟨⟨(R u93 Z1286 93),Z6436,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2363 109),Z3530,(R Z5376 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5383 u84 84) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1304,(R Z6456 u24 24),Z1304,Z1304⟩,(R u45 Z2394 45),Z3538⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5538 u96 96),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z6823 u24 24),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,Z2647,Z3847⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z5715 u96 96),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1736,Z7490,Z1736,Z1736⟩,(R (R Z2862 u24 24) u64 64),(R Z4494 u112 112)⟩,⟨⟨(R u29 Z1057 29),Z5968,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u103 Z2015 103),(R u124 Z3093 124),(R (R Z4821 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5430,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1345,Z6528,Z1345,Z1345⟩,(R u113 Z2517 113),Z3619⟩,⟨⟨(R u78 Z293 78),(R Z5579 u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1493 93),(R Z6947 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2714 113),Z3880⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5745 u96 96) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1809 103),(R Z7574 u24 24),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2921 113),(R Z4595 u106 106)⟩,⟨⟨Z1128,Z6057,Z1128,Z1128⟩,Z2156,Z3211,(R Z4862 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5466 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1375,Z6680,Z1375,Z1375⟩,(R u113 Z2550 113),Z3677⟩,⟨⟨Z406,Z5619,Z406,Z406⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z7109 u24 24),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,Z2770,(R Z4266 u84 84)⟩,⟨⟨(R Z933 u84 84),Z5784,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u104 Z1845 104),(R Z7639 u24 24),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u124 Z2983 124),(R Z4670 u106 106)⟩,⟨⟨Z1167,Z6212,Z1167,Z1167⟩,(R u44 Z2247 44),Z3326,(R Z5313 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5499 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1409,Z6793,Z1409,Z1409⟩,(R u49 Z2587 49),Z3794⟩,⟨⟨(R u12 Z520 12),(R Z5665 u106 106),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7229 u24 24),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2796,(R Z4350 u112 112)⟩,⟨⟨Z988,(R Z5839 u106 106),Z988,Z988⟩,⟨Z1943,Z7728,Z1943,Z1943⟩,(R u124 Z3030 124),(R (R (R Z4788 u72 72) u84 84) u96 96)⟩,⟨⟨Z1200,Z6360,Z1200,Z1200⟩,(R u109 Z2322 109),Z3434,(R (R Z5352 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5399 u84 84) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,(R Z6477 u24 24),Z1322,Z1322⟩,(R u49 Z2493 49),Z3572⟩,⟨⟨(R Z244 u77 77),Z5545,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1473 29),(R Z6827 u24 24),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2652 u60 60),Z3855⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5721 u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1761,(R Z7508 u24 24),Z1761,Z1761⟩,(R u104 Z2869 104),(R (R Z4527 u96 96) u106 106)⟩,⟨⟨(R u93 Z1082 93),(R Z5984 u24 24),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u104 (R u103 Z2057 103) 104),(R u45 (R u29 Z3121 29) 45),(R Z4834 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5438 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1353,Z6556,Z1353,Z1353⟩,Z2522,Z3637⟩,⟨⟨(R Z323 u39 39),(R Z5593 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1500,(R Z6972 u24 24),Z1500,Z1500⟩,Z2734,Z3885⟩,⟨⟨Z883,(R Z5754 u106 106),Z883,Z883⟩,⟨Z1818,Z7579,Z1818,Z1818⟩,(R u113 Z2939 113),(R Z4604 u112 112)⟩,⟨⟨Z1137,Z6120,Z1137,Z1137⟩,(R u44 Z2198 44),(R u128 Z3242 128),(R Z4875 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5474 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,(R Z6719 u24 24),Z1382,Z1382⟩,(R u113 Z2554 113),Z3756⟩,⟨⟨(R u65 Z440 65),(R Z5637 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1557 29),Z7125,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2777,(R Z4280 u84 84)⟩,⟨⟨Z953,(R Z5798 u106 106),Z953,Z953⟩,⟨(R u104 Z1857 104),(R Z7646 u24 24),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R Z2997 u106 106),(R Z4694 u112 112)⟩,⟨⟨Z1175,Z6228,Z1175,Z1175⟩,(R u44 (R u12 Z2255 12) 44),Z3339,(R Z5318 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5510 u96 96),Z141,Z141⟩,⟨Z1413,Z6803,Z1413,Z1413⟩,(R u113 Z2603 113),Z3818⟩,⟨⟨Z554,(R Z5673 u106 106),Z554,Z554⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7239,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u103 Z2819 103),Z4386⟩,⟨⟨Z997,(R (R Z5845 u106 106) u112 112),Z997,Z997⟩,⟨(R Z1948 u40 40),Z7789,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u124 Z3034 124),(R Z4799 u72 72)⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R Z6401 u24 24),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,Z2329,Z3498,(R (R Z5363 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5408 u84 84) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1330,(R Z6487 u24 24),Z1330,Z1330⟩,(R u113 Z2507 113),Z3594⟩,⟨⟨Z259,(R Z5554 u112 112),Z259,Z259⟩,⟨(R u29 Z1483 29),Z6835,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u124 Z2662 124),Z3868⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z1786 u39 39),Z7519,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u104 Z2876 104),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨Z1114,Z6008,Z1114,Z1114⟩,(R (R u104 (R Z2082 u72 72) 104) u112 112),(R u109 (R u93 Z3151 93) 109),(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5448,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1357,Z6584,Z1357,Z1357⟩,(R u49 Z2526 49),Z3644⟩,⟨⟨(R u103 Z342 103),(R (R Z5603 u96 96) u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1505 29),(R Z6979 u24 24),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2749,(R Z4016 u72 72)⟩,⟨⟨Z906,(R Z5772 u106 106),Z906,Z906⟩,⟨(R u44 Z1826 44),Z7588,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2963,(R Z4652 u106 106)⟩,⟨⟨Z1142,Z6164,Z1142,Z1142⟩,Z2235,(R u128 (R u124 Z3291 124) 128),(R (R Z4887 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5480,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1394,Z6753,Z1394,Z1394⟩,(R u113 Z2558 113),Z3762⟩,⟨⟨Z459,(R Z5643 u112 112),Z459,Z459⟩,⟨(R u93 Z1590 93),Z7204,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2781,(R (R Z4296 u84 84) u112 112)⟩,⟨⟨Z962,Z5803,Z962,Z962⟩,⟨Z1871,(R Z7680 u24 24),Z1871,Z1871⟩,Z3018,(R Z4703 u112 112)⟩,⟨⟨Z1182,Z6256,Z1182,Z1182⟩,(R u45 Z2299 45),Z3373,(R (R Z5329 u84 84) u96 96)⟩⟩,⟨⟨⟨Z160,Z5522,Z160,Z160⟩,⟨Z1418,Z6808,Z1418,Z1418⟩,(R u113 Z2613 113),Z3827⟩,⟨⟨(R Z562 u76 76),(R Z5689 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7290,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u103 Z2829 103),Z4418⟩,⟨⟨Z1004,(R Z5853 u112 112),Z1004,Z1004⟩,(R u104 Z1966 104),(R u128 (R u124 Z3079 124) 128),(R Z4811 u72 72)⟩,⟨⟨(R u29 Z1255 29),Z6412,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2334 45),Z3512,(R (R Z5371 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5420 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,Z6512,Z1341,Z1341⟩,(R u113 Z2512 113),Z3615⟩,⟨⟨(R u78 Z281 78),(R (R Z5567 u106 106) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1488 93),Z6842,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R Z2677 u84 84),Z3876⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z5738 u96 96) u112 112),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u103 Z1796 103),(R Z7568 u24 24),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u128 (R u104 Z2883 104) 128),(R Z4550 u96 96)⟩,⟨⟨(R Z1119 u24 24),Z6024,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R Z2133 u106 106),Z3183,(R (R Z4855 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5459 u96 96) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1368,Z6656,Z1368,Z1368⟩,(R u49 Z2530 49),Z3651⟩,⟨⟨Z354,(R Z5610 u106 106),Z354,Z354⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z7083 u24 24),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,Z2757,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z927,Z5778,Z927,Z927⟩,⟨(R u44 Z1833 44),(R Z7633 u24 24),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2970 u60 60),(R Z4658 u106 106)⟩,⟨⟨Z1146,(R Z6188 u24 24),Z1146,Z1146⟩,(R (R Z2240 u108 108) u111 111),Z3318,(R (R Z4894 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5493 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1403,Z6762,Z1403,Z1403⟩,(R u49 Z2577 49),Z3767⟩,⟨⟨(R u78 Z502 78),(R Z5654 u96 96),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1594 93),Z7218,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2786,(R Z4306 u84 84)⟩,⟨⟨(R Z983 u84 84),(R Z5810 u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7694,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z3024 u60 60),(R Z4708 u112 112)⟩,⟨⟨Z1196,Z6284,Z1196,Z1196⟩,(R u45 Z2312 45),Z3395,(R Z5340 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5533 u96 96),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u12 Z1425 12),Z6816,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u113 Z2617 113),Z3831⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z5701 u112 112),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1712,(R Z7332 u24 24),Z1712,Z1712⟩,(R u103 Z2833 103),(R Z4451 u112 112)⟩,⟨⟨(R Z1014 u24 24),(R Z5864 u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u104 (R u103 Z2006 103) 104),(R u128 (R u124 Z3085 124) 128),(R (R Z4815 u72 72) u96 96)⟩,⟨⟨(R u93 Z1287 93),Z6440,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 (R u78 Z2364 78) 109),Z3531,(R (R Z5377 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5385 u84 84) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R Z6460 u24 24),Z1307,Z1307⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3540⟩,⟨⟨(R u1 Z195 1),(R Z5540 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1468 29),(R Z6824 u24 24),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2649 u60 60),Z3848⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5718 u96 96) u106 106),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1757,Z7492,Z1757,Z1757⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),Z4498⟩,⟨⟨(R u93 Z1070 93),Z5976,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u103 Z2016 103),(R u128 (R u124 Z3096 124) 128),(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5431,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1347,Z6536,Z1347,Z1347⟩,(R u113 Z2518 113),Z3620⟩,⟨⟨(R Z296 u72 72),(R Z5580 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1495 93),(R Z6959 u24 24),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2720 113),Z3881⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5746 u96 96) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1810 103),(R Z7575 u24 24),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2927 113),(R Z4601 u112 112)⟩,⟨⟨Z1132,Z6060,Z1132,Z1132⟩,Z2161,(R Z3233 u64 64),(R (R Z4863 u72 72) u112 112)⟩⟩,⟨⟨⟨Z87,(R Z5468 u112 112),Z87,Z87⟩,⟨Z1376,Z6684,Z1376,Z1376⟩,(R u113 Z2551 113),Z3679⟩,⟨⟨(R u1 Z408 1),(R Z5620 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1553,(R Z7112 u24 24),Z1553,Z1553⟩,Z2773,(R (R Z4270 u84 84) u96 96)⟩,⟨⟨Z934,Z5788,Z934,Z934⟩,⟨Z1847,(R Z7640 u24 24),Z1847,Z1847⟩,(R u124 Z2985 124),(R Z4671 u106 106)⟩,⟨⟨(R Z1169 u24 24),Z6216,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u44 (R u12 Z2249 12) 44),Z3328,(R Z5314 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5501 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1410,(R Z6794 u24 24),Z1410,Z1410⟩,(R u49 Z2589 49),Z3799⟩,⟨⟨(R u12 Z522 12),(R Z5667 u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7232 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2802,(R Z4352 u112 112)⟩,⟨⟨Z991,(R Z5841 u106 106),Z991,Z991⟩,⟨(R Z1945 u40 40),Z7730,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u124 Z3031 124),(R (R (R Z4792 u72 72) u84 84) u106 106)⟩,⟨⟨Z1231,Z6368,Z1231,Z1231⟩,(R u109 Z2323 109),Z3489,(R Z5353 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5401 u84 84) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1323,(R Z6480 u24 24),Z1323,Z1323⟩,(R u49 Z2496 49),Z3575⟩,⟨⟨Z247,(R Z5546 u112 112),Z247,Z247⟩,⟨(R u29 Z1474 29),Z6829,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2653 u60 60),Z3856⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5723 u96 96),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R Z1762 u106 106),(R Z7510 u24 24),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u104 Z2872 104),(R (R Z4528 u96 96) u106 106)⟩,⟨⟨(R u93 Z1083 93),Z5988,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u104 (R u103 Z2059 103) 104),(R u109 (R u93 Z3141 93) 109),(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5441,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1354,Z6560,Z1354,Z1354⟩,(R u49 Z2523 49),Z3639⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R Z5599 u96 96),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R u29 Z1501 29),(R Z6973 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2736,Z3886⟩,⟨⟨Z894,(R Z5768 u106 106),Z894,Z894⟩,⟨(R u44 Z1820 44),Z7584,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2942,Z4614⟩,⟨⟨Z1138,(R Z6124 u24 24),Z1138,Z1138⟩,(R u44 Z2199 44),(R u128 Z3244 128),(R (R Z4883 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5475,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1383,(R Z6736 u24 24),Z1383,Z1383⟩,(R u113 Z2555 113),Z3758⟩,⟨⟨(R u65 Z446 65),(R Z5638 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1564 29),Z7126,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2778,(R (R Z4286 u84 84) u106 106)⟩,⟨⟨Z954,(R Z5800 u106 106),Z954,Z954⟩,⟨Z1860,(R Z7654 u24 24),Z1860,Z1860⟩,Z2999,(R Z4696 u112 112)⟩,⟨⟨Z1179,Z6240,Z1179,Z1179⟩,(R u44 (R u12 Z2257 12) 44),Z3351,(R Z5321 u84 84)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z5515,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1414,Z6804,Z1414,Z1414⟩,(R u113 Z2604 113),Z3820⟩,⟨⟨(R u79 Z555 79),(R Z5675 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7245,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u103 Z2823 103),(R Z4394 u106 106)⟩,⟨⟨Z998,(R (R Z5846 u106 106) u112 112),Z998,Z998⟩,⟨(R Z1950 u40 40),Z7835,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u124 Z3035 124),(R Z4801 u72 72)⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z6403 u24 24),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,(R u45 Z2330 45),Z3500,(R (R Z5364 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5410 u84 84) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1335,(R Z6488 u24 24),Z1335,Z1335⟩,(R u113 Z2509 113),Z3596⟩,⟨⟨Z263,Z5557,Z263,Z263⟩,⟨(R u93 Z1484 93),Z6836,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u124 Z2665 124),Z3873⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z5734 u96 96) u106 106),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1788 u39 39),Z7520,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u128 (R u104 Z2880 104) 128),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨(R Z1116 u24 24),Z6012,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u45 Z2090 45),(R Z3180 u64 64),(R (R Z4849 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5449 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,Z6588,Z1358,Z1358⟩,(R u49 Z2527 49),Z3645⟩,⟨⟨(R u79 Z343 79),(R Z5604 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1507 29),Z6989,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2750,(R (R Z4022 u72 72) u106 106)⟩,⟨⟨Z907,(R Z5773 u106 106),Z907,Z907⟩,⟨(R u44 Z1827 44),Z7602,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2965,(R (R Z4654 u106 106) u112 112)⟩,⟨⟨Z1143,Z6172,Z1143,Z1143⟩,(R (R Z2236 u108 108) u111 111),(R u128 (R u124 Z3295 124) 128),(R (R Z4888 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5488 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1395,Z6754,Z1395,Z1395⟩,Z2574,Z3763⟩,⟨⟨(R u12 Z463 12),(R Z5645 u112 112),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z7212,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,Z2782,(R Z4297 u84 84)⟩,⟨⟨Z979,Z5806,Z979,Z979⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7682 u24 24),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z3020 u60 60),(R Z4704 u112 112)⟩,⟨⟨Z1190,Z6260,Z1190,Z1190⟩,(R u45 Z2301 45),Z3385,(R Z5330 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5526,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u12 Z1419 12),Z6809,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2614 113),Z3828⟩,⟨⟨(R u12 Z567 12),Z5694,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7320 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u103 Z2830 103),(R Z4442 u106 106)⟩,⟨⟨Z1005,(R Z5855 u112 112),Z1005,Z1005⟩,Z1969,(R u124 Z3080 124),(R Z4812 u72 72)⟩,⟨⟨(R u29 Z1266 29),Z6416,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u45 Z2335 45),Z3527,(R Z5373 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5424 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1342,Z6516,Z1342,Z1342⟩,(R u113 Z2513 113),Z3616⟩,⟨⟨(R u78 Z282 78),(R Z5572 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1489 93),Z6850,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2682 49),Z3877⟩,⟨⟨Z830,(R Z5739 u96 96),Z830,Z830⟩,⟨Z1799,(R Z7569 u24 24),Z1799,Z1799⟩,(R u104 Z2885 104),(R Z4561 u106 106)⟩,⟨⟨(R Z1121 u24 24),Z6036,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u44 Z2150 44),(R u128 Z3195 128),(R (R Z4857 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5460 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1369,Z6664,Z1369,Z1369⟩,(R u49 Z2531 49),Z3656⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z5611,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1533 93),(R Z7095 u24 24),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2764,(R Z4254 u84 84)⟩,⟨⟨Z929,(R Z5779 u112 112),Z929,Z929⟩,⟨Z1834,(R Z7634 u24 24),Z1834,Z1834⟩,(R Z2972 u60 60),(R Z4659 u106 106)⟩,⟨⟨Z1147,Z6192,Z1147,Z1147⟩,(R Z2241 u111 111),Z3319,(R (R Z4896 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5494 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1406,(R Z6767 u24 24),Z1406,Z1406⟩,(R u49 Z2578 49),Z3771⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5658 u96 96) u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z7224,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,Z2787,(R Z4308 u84 84)⟩,⟨⟨(R Z984 u84 84),Z5813,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7699,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 Z3026 124),Z4718⟩,⟨⟨Z1197,Z6352,Z1197,Z1197⟩,(R u109 Z2314 109),Z3397,(R Z5342 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5535 u96 96) u106 106),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u12 Z1427 12),(R Z6818 u24 24),(R u12 Z1427 12),(R u12 Z1427 12)⟩,Z2626,Z3832⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z5707,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1723,(R Z7341 u24 24),Z1723,Z1723⟩,Z2835,(R Z4452 u112 112)⟩,⟨⟨Z1042,(R Z5868 u112 112),Z1042,Z1042⟩,(R u104 (R u103 Z2009 103) 104),(R u124 Z3087 124),(R Z4816 u72 72)⟩,⟨⟨(R u93 Z1292 93),(R Z6449 u24 24),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 (R u78 Z2365 78) 109),Z3533,(R Z5378 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5397 u84 84) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1316,(R Z6472 u24 24),Z1316,Z1316⟩,(R u49 Z2490 49),Z3564⟩,⟨⟨(R u65 Z226 65),(R Z5541 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1470 29),(R Z6825 u24 24),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R Z2650 u60 60),Z3852⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5719 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1759 u106 106),(R Z7501 u24 24),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z4518 u96 96)⟩,⟨⟨(R u93 Z1076 93),Z5980,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u103 Z2022 103),(R u124 (R Z3102 u108 108) 124),(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5432 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1348,Z6548,Z1348,Z1348⟩,(R u113 Z2519 113),Z3632⟩,⟨⟨Z300,Z5582,Z300,Z300⟩,⟨(R u93 Z1497 93),Z6960,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2726 113),Z3883⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5748 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1811,(R Z7576 u24 24),Z1811,Z1811⟩,(R u113 Z2928 113),(R Z4602 u112 112)⟩,⟨⟨Z1133,Z6068,Z1133,Z1133⟩,Z2189,(R Z3234 u64 64),(R (R Z4869 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5471,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1380,Z6692,Z1380,Z1380⟩,(R u113 Z2552 113),Z3708⟩,⟨⟨Z429,(R (R Z5633 u106 106) u112 112),Z429,Z429⟩,⟨(R u29 Z1554 29),(R Z7113 u24 24),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2775,(R Z4275 u84 84)⟩,⟨⟨Z936,(R Z5796 u106 106),Z936,Z936⟩,⟨(R u104 Z1851 104),(R Z7641 u24 24),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u124 Z2987 124),(R Z4672 u106 106)⟩,⟨⟨(R Z1170 u24 24),Z6220,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u44 (R u12 Z2251 12) 44),Z3335,(R (R Z5316 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5502 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1411,Z6795,Z1411,Z1411⟩,(R u49 Z2591 49),Z3800⟩,⟨⟨(R u79 Z550 79),Z5668,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7236 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R Z2810 u39 39),Z4374⟩,⟨⟨Z992,(R Z5842 u106 106),Z992,Z992⟩,⟨(R Z1946 u40 40),Z7735,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u124 Z3032 124),(R (R (R Z4794 u72 72) u84 84) u112 112)⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z6392,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,(R u109 Z2325 109),Z3495,(R (R Z5358 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5402 u84 84) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1327,(R Z6484 u24 24),Z1327,Z1327⟩,(R u49 Z2505 49),Z3589⟩,⟨⟨Z250,(R Z5552 u106 106),Z250,Z250⟩,⟨(R u29 Z1477 29),Z6830,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2654 u60 60),Z3861⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5724 u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R Z1763 u106 106),Z7512,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u128 (R u104 Z2874 104) 128),(R (R Z4533 u96 96) u112 112)⟩,⟨⟨Z1091,Z5992,Z1091,Z1091⟩,(R u104 (R u103 Z2062 103) 104),(R u109 (R u93 Z3147 93) 109),(R (R Z4844 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5443 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1355,Z6564,Z1355,Z1355⟩,(R u49 Z2524 49),Z3641⟩,⟨⟨(R u79 Z340 79),(R (R Z5601 u96 96) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1502 29),(R Z6976 u24 24),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2738,Z3939⟩,⟨⟨Z900,(R (R Z5769 u106 106) u112 112),Z900,Z900⟩,⟨Z1821,Z7585,Z1821,Z1821⟩,Z2946,Z4618⟩,⟨⟨Z1139,Z6136,Z1139,Z1139⟩,Z2230,(R u128 Z3246 128),(R (R (R Z4884 u72 72) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5476 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1388,Z6751,Z1388,Z1388⟩,(R u113 Z2556 113),Z3759⟩,⟨⟨(R u65 Z447 65),Z5639,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1566 29),Z7165,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2779,(R (R Z4288 u84 84) u106 106)⟩,⟨⟨Z959,(R Z5801 u106 106),Z959,Z959⟩,⟨(R u104 Z1863 104),(R Z7655 u24 24),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z3011,(R Z4701 u112 112)⟩,⟨⟨Z1180,(R Z6248 u24 24),Z1180,Z1180⟩,(R u44 (R u12 Z2260 12) 44),Z3352,(R (R Z5322 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5516 u112 112),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1415,(R Z6806 u24 24),Z1415,Z1415⟩,(R u113 Z2605 113),Z3823⟩,⟨⟨(R u79 Z556 79),Z5679,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7246,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u103 Z2827 103),(R Z4402 u112 112)⟩,⟨⟨Z999,(R Z5849 u106 106),Z999,Z999⟩,⟨(R u104 Z1962 104),Z7844,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3044,(R (R Z4806 u72 72) u106 106)⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z6404 u24 24),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,(R u45 Z2331 45),Z3506,(R (R (R Z5368 u84 84) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5411 u84 84) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1336,Z6496,Z1336,Z1336⟩,(R u113 Z2510 113),Z3613⟩,⟨⟨(R Z268 u14 14),Z5558,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1485 93),Z6837,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u124 Z2668 124),Z3874⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z5736 u96 96) u106 106),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1789,Z7559,Z1789,Z1789⟩,(R u128 Z2881 128),(R Z4538 u96 96)⟩,⟨⟨(R Z1117 u24 24),Z6016,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2121 109),(R Z3181 u64 64),(R (R (R Z4852 u72 72) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5452,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1359,Z6592,Z1359,Z1359⟩,(R u49 Z2528 49),Z3647⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z5606 u96 96),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u29 Z1509 29),Z6990,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2751,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z908,(R Z5774 u112 112),Z908,Z908⟩,⟨Z1828,Z7603,Z1828,Z1828⟩,(R Z2968 u60 60),(R (R Z4655 u106 106) u112 112)⟩,⟨⟨Z1144,Z6180,Z1144,Z1144⟩,(R (R Z2237 u108 108) u111 111),(R u128 (R u124 Z3301 124) 128),(R (R Z4889 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5489 u106 106) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1400,Z6755,Z1400,Z1400⟩,Z2575,Z3764⟩,⟨⟨(R u12 Z475 12),(R Z5646 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1592 93),(R Z7215 u24 24),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2783,(R Z4299 u84 84)⟩,⟨⟨Z980,(R Z5807 u112 112),Z980,Z980⟩,⟨(R u109 Z1905 109),Z7688,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z3022 u60 60),(R Z4706 u112 112)⟩,⟨⟨Z1193,Z6272,Z1193,Z1193⟩,(R u45 Z2303 45),Z3390,(R Z5334 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5527 u112 112),Z164,Z164⟩,⟨(R u12 Z1421 12),Z6814,(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u113 Z2615 113),Z3829⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z5698 u112 112),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7321,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2831,(R Z4449 u112 112)⟩,⟨⟨Z1009,(R Z5856 u112 112),Z1009,Z1009⟩,Z1975,(R u124 Z3082 124),(R Z4813 u72 72)⟩,⟨⟨(R u93 Z1281 93),Z6432,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2337 45),Z3528,(R (R Z5375 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5426 u112 112),Z35,Z35⟩,⟨Z1343,Z6520,Z1343,Z1343⟩,(R u113 Z2514 113),Z3617⟩,⟨⟨(R u78 Z290 78),Z5576,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1490 93),Z6854,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2708 113),Z3878⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5742 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,(R Z7572 u24 24),Z1800,Z1800⟩,(R u128 (R u104 Z2886 104) 128),(R Z4563 u106 106)⟩,⟨⟨Z1122,Z6052,Z1122,Z1122⟩,(R u44 Z2151 44),(R u128 Z3199 128),(R (R Z4858 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5462 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1370,Z6668,Z1370,Z1370⟩,(R u49 Z2532 49),Z3672⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z5612 u112 112),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z7096,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,Z2768,(R Z4258 u84 84)⟩,⟨⟨(R Z930 u84 84),(R Z5781 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u44 Z1838 44),(R Z7637 u24 24),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u124 Z2976 124),(R Z4667 u106 106)⟩,⟨⟨Z1148,Z6196,Z1148,Z1148⟩,(R u44 Z2243 44),Z3320,(R (R Z4897 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5495,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1407,Z6768,Z1407,Z1407⟩,(R u49 Z2579 49),Z3773⟩,⟨⟨Z512,(R Z5661 u96 96),Z512,Z512⟩,⟨(R (R Z1627 u16 16) u24 24),Z7225,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2789,(R Z4310 u84 84)⟩,⟨⟨(R Z985 u84 84),Z5816,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1917 109),Z7725,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z3028 124),Z4730⟩,⟨⟨Z1198,(R Z6353 u24 24),Z1198,Z1198⟩,(R u109 Z2315 109),Z3399,(R Z5346 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5536 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u12 Z1430 12),(R Z6819 u24 24),(R u12 Z1430 12),(R u12 Z1430 12)⟩,Z2628,Z3842⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5710 u96 96) u106 106),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1733,Z7390,Z1733,Z1733⟩,Z2840,Z4466⟩,⟨⟨(R u29 Z1044 29),Z5956,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u104 (R u103 Z2010 103) 104),(R u128 (R u124 Z3089 124) 128),(R Z4817 u72 72)⟩,⟨⟨(R u93 Z1293 93),(R Z6451 u24 24),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2383 45),Z3534,(R Z5380 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20172 ok20172)
