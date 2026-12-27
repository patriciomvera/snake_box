import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35824 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178773) (lf 129757942218856) (lf 155653)) (node (lf 8191210140077751713934) (lf 9371765728147973521432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 131953475846196) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401323098192) (lf 1130522266879852612) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 83572078723204) (lf 3375437) (lf 7969876246530466807864) (lf 83572078723204)) (node (lf 11068532865973856010252) (lf 819740899189112860) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745161) (lf 1008922871206674508) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 118756383326216) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 86866519457822) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 1130522263121756172) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695761) (lf 828759097855115276) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551489900678) (lf 131954482479176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 8264952088618760306734) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 16845832248) (lf 14564384921) (lf 14564384921)) (node (lf 140204310323383) (lf 1107982275423682582) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335443) (lf 3408159) (lf 7231952429390097743908) (lf 1335443)) (node (lf 125906229502117) (lf 963853888912982040) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 1080963973643862070) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1130538759688732742) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932939) (lf 3293529) (lf 8560226107782356140102) (lf 42333143932939)) (node (lf 1433647) (lf 954848888547278876) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 131955757547606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 7674593206973476683784) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 711654507528044572) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 9371909846634584522782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 1130533258372415502) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177937) (lf 135249460641806) (lf 16175177937) (lf 16175177937))) (node (node (lf 10330573028832560988168) (lf 1144030866671910996) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564861) (lf 963865983540854830) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 16846323828) (lf 1810643) (lf 1810643)) (node (lf 16443580601) (lf 135250937036836) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 9002839861568947552294) (lf 11074117765)) (node (lf 1035927981531652258) (lf 6420178592157042720796) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125358554259650) (lf 1080969471201968192) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315693637) (lf 1108013062084804712) (lf 7315693637) (lf 7315693637))) (node (node (lf 2080497671) (lf 3260771) (lf 2080497671) (lf 2080497671)) (node (lf 131403384971431) (lf 6420241643651337650206) (lf 131403384971431) (lf 131403384971431)) (node (lf 14966907023) (lf 747682759421771784) (lf 14966907023) (lf 14966907023)) (node (lf 132507057823917) (lf 7969822176946659196936) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17044108140551) (lf 13087522846) (lf 17044108140551) (lf 17044108140551)) (node (lf 93696104730988573316399126) (lf 8855247897879028072492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 1130531059751780372) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 11812372500) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850651272) (lf 6420169582758764707864) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548349) (lf 139649654702126) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 936839987327189019) (lf 6510321741) (lf 6510321741)) (node (lf 17114783983) (lf 15973351534) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 1044942877501489220) (lf 10134560903)) (node (lf 1333122668064702472) (lf 9371720694350722990108) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 40136939708425) (lf 139650862661696) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 8559928836122088685576) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1225023080049508360) (lf 3482023) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 131954281685166) (lf 810734799445983262) (lf 131954281685166) (lf 131954281685166)) (node (lf 6510223433) (lf 1130534357481406472) (lf 6510223433) (lf 6510223433)) (node (lf 132507192058031) (lf 8707908112678497615880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985504407) (lf 864791188510081078) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 11543314476) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 1130531059885998102) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975162455) (lf 7674674278363839266836) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 846763051944411276) (lf 783709902878392344) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 1008905279020531764) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 138005085290612) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 134153572876356) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3211543) (lf 135255768875116) (lf 1106053)) (node (lf 417827) (lf 7896071238244798824472) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 15101305049) (lf 1130534361507938372) (lf 15101305049) (lf 15101305049))) (node (node (lf 10201669766) (lf 3539277) (lf 8560226100085774745656) (lf 10201669766)) (node (lf 95119232770189) (lf 9371765730346996776988) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877768) (lf 14362001484) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 134149546344456) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801122309) (lf 3473791) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973740181) (lf 1144001175227007006) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 1098963530625744908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 7969822179145682452492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301653) (lf 116561319460940) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 819750794793762862) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 13288824902) (lf 15101272217) (lf 15101272217)) (node (lf 16577896681) (lf 7969930271034297679894) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 8560262117887677497380) (lf 1409359877)) (node (lf 1026919682631049378) (lf 8265096191712208519192) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 8855392018564662329398) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1130534362313244752) (lf 1892515) (lf 1892515))) (node (node (lf 5167751181) (lf 3490139) (lf 8560262142076933308496) (lf 5167751181)) (node (lf 11142328842320922066958) (lf 1144000075715411996) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114897932) (lf 139654083887216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 828759097586679816) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626117) (lf 89620667269148) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 9372026940224896368670) (lf 1499191) (lf 1499191)) (node (lf 65426915254355) (lf 10403086356) (lf 65426915254355) (lf 65426915254355)) (node (lf 16175145137) (lf 936845489046421518) (lf 16175145137) (lf 16175145137))) (node (node (lf 119307280507029) (lf 14362894422) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056381) (lf 1008901980485681198) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 828752501791981604) (lf 1827027) (lf 1827027)) (node (lf 1777849) (lf 108862791794726) (lf 1777849) (lf 1777849)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 8560262118987189125158) (lf 13221798021)) (node (lf 3825524773) (lf 711654508132024348) (lf 3825524773) (lf 3825524773)) (node (lf 1026937276495052932) (lf 1080969471202000960) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 1130537662861443182) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480971) (lf 3178857) (lf 10671480971) (lf 10671480971)) (node (lf 8781442908838841073806) (lf 774706002426953758) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074081079438) (lf 1130504670667014152) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130307833233580) (lf 7674728314962298044424) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 30238650327059) (lf 94568939356204) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107859607) (lf 819749695013699628) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1130537656821645332) (lf 118211661586583) (lf 118211661586583)) (node (lf 1675403390463148084) (lf 114359142055956) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1286299) (lf 8264843990133075312664) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 9371765743541136310324) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 1130531060959739942) (lf 6241755165) (lf 6241755165)) (node (lf 2089185) (lf 108863999754296) (lf 2089185) (lf 2089185)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 1044943977013116998) (lf 11208351879)) (node (lf 11745468587) (lf 8264925057125391384604) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 139646433067080) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 82472499068936) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3309941) (lf 1543675923) (lf 1543675923)) (node (lf 92487031301390908245950482) (lf 9371756724247253647390) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16107962577) (lf 1130538755527983112) (lf 16107962577) (lf 16107962577)) (node (lf 17114718443) (lf 90169349013516) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782161559) (lf 963877534855512118) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 1080958476085723180) (lf 4362543159) (lf 4362543159)) (node (lf 48934106505241) (lf 1130537656955863062) (lf 48934106505241) (lf 48934106505241)) (node (lf 13798700558169410289718) (lf 11812388886) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8117414155484147122316) (lf 6715425574329711493144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 954862082686812212) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 1130517868027969592) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 127556637229126) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 6789149506826970382372) (lf 1597573)) (node (lf 1466531) (lf 83567984574488) (lf 1466531) (lf 1466531)) (node (lf 175926223028284) (lf 9371810780636921724982) (lf 175926223028284) (lf 175926223028284)) (node (lf 942181) (lf 1130517868967493702) (lf 942181) (lf 942181))) (node (node (lf 9597722763) (lf 3359063) (lf 8560181070686570725444) (lf 9597722763)) (node (lf 130304007577741) (lf 105563585773596) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175328511995280900106) (lf 1144046255204073548) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7047274569) (lf 6789140484234552836104) (lf 7047274569) (lf 7047274569))) (node (node (lf 86321931657363) (lf 131954482479139) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 10603823134) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 738675560569667598) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192074449) (lf 90169483231246) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48932092846103) (lf 622659) (lf 48932092846103) (lf 48932092846103)) (node (lf 499739) (lf 9371765740242601426990) (lf 499739) (lf 499739)) (node (lf 761931) (lf 14496235547) (lf 761931) (lf 761931)) (node (lf 2023609) (lf 101166076067876) (lf 2023609) (lf 2023609)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 972874287676063782) (lf 2483200005)) (node (lf 1368103) (lf 8265105198911463276568) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 117659958689846) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 1130531064315183192) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 3408225) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524510351) (lf 116558702215196) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966988999) (lf 698139315229851656) (lf 14966988999) (lf 14966988999)) (node (lf 1941613) (lf 972874285662797832) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 10469531676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 95669054717996) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 138000521658388) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913395) (lf 7969822180245194080270) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094446217) (lf 15033720928) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056383) (lf 8265096203806836424750) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 1130522264732368932) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 135251071254566) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 972878686393663544) (lf 1543626759)) (node (lf 7046897703) (lf 86871887822876) (lf 7046897703) (lf 7046897703)) (node (lf 98531217821732469624815622) (lf 8855392024062220468288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 792710509358055432) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3162479) (lf 11745222791) (lf 11745222791)) (node (lf 106114751783085) (lf 7084333437505344225310) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1130512367248523272) (lf 1712209) (lf 1712209)) (node (lf 69826572574823) (lf 7969885227341442498568) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47832447049751) (lf 878307492130979886) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 864785691287486508) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 16845553686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662517) (lf 134150351650836) (lf 16443662517) (lf 16443662517))) (node (node (lf 1286173) (lf 7084261376612771282968) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 7896071253637961613364) (lf 12953559213) (lf 12953559213)) (node (lf 123160135106716) (lf 138001058758712) (lf 123160135106716) (lf 123160135106716)) (node (lf 1974465) (lf 129754720993336) (lf 1974465) (lf 1974465)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 1044953872617767000) (lf 13356032135)) (node (lf 15772016811) (lf 7084360458003596869660) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 1008923970718318664) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 8559964864919107715080) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 100066161770526) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1130494775330652172) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 107761535320076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488007) (lf 105557948653632) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 116559775957036) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287234073) (lf 16845668388) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577880247) (lf 114359276273686) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960965571011592206) (lf 8264952076524132401176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 1144013269854945332) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 1130533261190987832) (lf 1826975) (lf 1826975)) (node (lf 3547567) (lf 129756331606096) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 9002758795676143108132) (lf 1597575)) (node (lf 55528894341157) (lf 1080947480969412632) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575601) (lf 12214403126) (lf 12953575601) (lf 12953575601)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3490135) (lf 8707836088069808390212) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1008892084880998428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 123159530176596) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 9002749773083725561864) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525670547) (lf 107212584878104) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 116558836432926) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 972862741193359374) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 107761669537806) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48932092846089) (lf 963886881576763476) (lf 48932092846089) (lf 48932092846089)) (node (lf 516123) (lf 8855301942174068244526) (lf 516123) (lf 516123)) (node (lf 778267) (lf 16846225512) (lf 778267) (lf 778267)) (node (lf 2007273) (lf 118758262374436) (lf 2007273) (lf 2007273)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 7231952430489609371686) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 131951596797976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 131953610063926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1130538760896692312) (lf 7852597349) (lf 7852597349))) (node (node (lf 94568470126730) (lf 3514795) (lf 94568470126730) (lf 94568470126730)) (node (lf 105015240155279) (lf 9371954881531346681884) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730767) (lf 10402988040) (lf 16040730767) (lf 16040730767)) (node (lf 13429734148749317144652) (lf 1107982274484158472) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7822230220957683957892) (lf 954849988058832926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 810742495758942252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 1130512368053829652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880275) (lf 82473304375316) (lf 16577880275) (lf 16577880275))) (node (node (lf 972861642219094152) (lf 16107724912) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1400987) (lf 117659421818926) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 828753601303609382) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529086) (lf 13960085584) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 1107986675215024184) (lf 4764917767)) (node (lf 7046733833) (lf 774704902646890524) (lf 7046733833) (lf 7046733833)) (node (lf 1035945575395639430) (lf 9371909865326282195008) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 78074452492296) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435940877) (lf 3309935) (lf 5435940877) (lf 5435940877)) (node (lf 105564995961004) (lf 95668115193886) (lf 105564995961004) (lf 105564995961004)) (node (lf 62128917192781) (lf 1044920334828765192) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584176538450182190) (lf 8560226073697495678984) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 87421443301523) (lf 13087653934) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 105564659515436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1130511268676403222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1103514964915290292) (lf 972874286468104212) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478164998020038606860) (lf 9371657641756916432920) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 9371810779537410097204) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 138003206242392) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 114362363281476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 204809) (lf 3457353) (lf 1108013063494090856) (lf 204809)) (node (lf 11068316684945203691532) (lf 8264952078723155656732) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259970569) (lf 15033172040) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 101164197019656) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 7896071241543333707806) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 882790748511567884) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 129751768203276) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 123156845821996) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384981) (lf 1441915) (lf 14564384981) (lf 14564384981)) (node (lf 16577781975) (lf 135249997512726) (lf 16577781975) (lf 16577781975))) (node (node (lf 855771350710796430) (lf 7822239225953552613400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114341567) (lf 8265105214304626065460) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 891820488761327684) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440913) (lf 127557845188696) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 130857453863016) (lf 155655)) (node (lf 303139) (lf 864774696171208728) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 139650057355316) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 1044942876092203076) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 83572078723204) (lf 3391821) (lf 8560172056890246201400) (lf 83572078723204)) (node (lf 97318390292645) (lf 7822239228152575868956) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877828) (lf 1080980466318344268) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 127552476479496) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 963857187447832606) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 1044920335097200652) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662171728) (lf 936845488912203788) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7896026205551422750854) (lf 1335368) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 98967723868206) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272277) (lf 13153894427) (lf 15101272277) (lf 15101272277)) (node (lf 140204310192311) (lf 7674674279463350894614) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3440927) (lf 7969822192339821985828) (lf 1597587)) (node (lf 125905692565637) (lf 1080947480969445400) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 12214435894) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 972891874627551259) (lf 1925351) (lf 1925351))) (node (node (lf 5167489029) (lf 3359067) (lf 8560262136579375169606) (lf 5167489029)) (node (lf 61026049777679) (lf 1008892084881031196) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 139652339056726) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960523) (lf 7969741112153366380552) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516071190661) (lf 774708756574732316) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 123155906297886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1098963530759962638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177905) (lf 792723703900438542) (lf 16175177905) (lf 16175177905))) (node (node (lf 10330573028832560971784) (lf 1080981565829988419) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548467) (lf 11677532206) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 16510050422) (lf 1810635) (lf 1810635)) (node (lf 16443449529) (lf 11812519974) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 7969930279830390702118) (lf 13221601413)) (node (lf 1035923583015338118) (lf 6641539521041959993372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 116561454579844) (lf 12885491776) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315693605) (lf 1130538761970434152) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154370575) (lf 3309923) (lf 3154370575) (lf 3154370575)) (node (lf 131403384938639) (lf 6641602572536254922782) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 1130494775062216712) (lf 16040648847) (lf 16040648847)) (node (lf 131957302051044) (lf 8560117987306438590472) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 30238650343447) (lf 1144021518340046878) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 98967589650476) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 1130533258775068692) (lf 135804250415303) (lf 135804250415303)) (node (lf 64328208916533) (lf 101165002326036) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1269787) (lf 6641530511643681980440) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 7084369478396991160372) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 1130517866820010022) (lf 6510321693) (lf 6510321693)) (node (lf 17114718399) (lf 16376004724) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 1107993272284790852) (lf 11208302727)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 116553870311496) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455))) (node (node (lf 149538950201356) (lf 3178869) (lf 149538950201356) (lf 149538950201356)) (node (lf 131954281685164) (lf 8264952079822667284510) (lf 131954281685164) (lf 131954281685164)) (node (lf 7583965257) (lf 1098963530357309448) (lf 7583965257) (lf 7583965257)) (node (lf 17114734831) (lf 78074720927756) (lf 17114734831) (lf 17114734831))) (node (node (lf 118208171548823) (lf 954863182198366262) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 1144008871808401452) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603545) (lf 1130533258909286422) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975162423) (lf 7969822183543728963604) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 990878240020267148) (lf 783709903146827800) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 1080962874132201524) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 138005219508342) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 135253084520516) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 135255903092846) (lf 1138821)) (node (lf 1351843) (lf 8265006119719660945432) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 7896071254737473241142) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 1130537660042870852) (lf 15101305041) (lf 15101305041))) (node (node (lf 10201669764) (lf 3195219) (lf 8560262128882793775160) (lf 10201669764)) (node (lf 103915728511141) (lf 864776895462899740) (lf 103915728511141) (lf 103915728511141)) (node (lf 99135754527527676485861384) (lf 15033172044) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 135249057988616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371656237074) (lf 3506559) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 99517816152213) (lf 954849988058906654) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 1107970729880502284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194349) (lf 8707691942095406694412) (lf 16175194349) (lf 16175194349))) (node (node (lf 48929945346069) (lf 117660831105100) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992472) (lf 7896026214343152943150) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627905638552) (lf 16845946950) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16577896633) (lf 8560226081394077073430) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 828759099599945766) (lf 4630585349)) (node (lf 1026915284114751620) (lf 8855392002071987912728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 116560447045686) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130537660848177232) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888517) (lf 3539291) (lf 8707836094666878156880) (lf 24740957888517)) (node (lf 11142328850567594852366) (lf 7896161312436369653788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027415751) (lf 698134917183275016) (lf 14027415751) (lf 14027415751)) (node (lf 15906726059) (lf 882802293115224072) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525670533) (lf 107212853313564) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 139648580960286) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 16845537300) (lf 65426915254343) (lf 65426915254343)) (node (lf 132506789224625) (lf 1044931880103510030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094462601) (lf 1144031961552699427) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 1080959575597350958) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 1130504672546062372) (lf 1827019) (lf 1827019)) (node (lf 15638143161) (lf 114360350015526) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 882806693846089784) (lf 7231862348606289805445)) (node (lf 2617548809) (lf 7822131141761518780444) (lf 2617548809) (lf 2617548809)) (node (lf 1630279) (lf 12885524544) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304034852) (lf 1130538762373087342) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 11745222795) (lf 3211625) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 8855211861385427648542) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159822) (lf 882790748243132424) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 131957302001836) (lf 7969876220142187741192) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 47830836371475) (lf 963864884028997667) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669479) (lf 7822239236948668891180) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1107970730417373204) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724904574675183108148) (lf 118757188632596) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302683) (lf 85772107743256) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 864790089333997620) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 1130533259983028262) (lf 15101305045) (lf 15101305045)) (node (lf 2089153) (lf 114361557975096) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 972891880533196880) (lf 13355835527)) (node (lf 11611234443) (lf 95667980976156) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 963886874261880904) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 792716006916276232) (lf 7047274535) (lf 7047274535))) (node (node (lf 5570224147) (lf 3342709) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 819741998432305182) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1130481581190922252) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 91268860657676) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488019) (lf 12214255651) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 11543347244) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332425) (lf 1107970730551590934) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086115580952630) (lf 101165136543766) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1302559) (lf 7084360455804573614104) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 1008905279020564532) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 1130522266074546232) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 135253218738246) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 7231871364596804927524) (lf 1138823)) (node (lf 1351717) (lf 954846689523990552) (lf 1351717) (lf 1351717)) (node (lf 175926223028280) (lf 954863182198407222) (lf 175926223028280) (lf 175926223028280)) (node (lf 942183) (lf 972886381565771846) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3408215) (lf 7969930296323065118788) (lf 11476770955)) (node (lf 130303739076749) (lf 9371810766343270563868) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 17046683724) (lf 1925323) (lf 1925323)) (node (lf 7584161893) (lf 7231862342004387381256) (lf 7584161893) (lf 7584161893))) (node (node (lf 99516071190675) (lf 783709901133471768) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 1144001175227039774) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 828747553117241358) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192074417) (lf 91268994875406) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759285257) (lf 1597516) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007677) (lf 864786790799114286) (lf 1007677) (lf 1007677)) (node (lf 761883) (lf 14496784472) (lf 761883) (lf 761883)) (node (lf 16577798361) (lf 107763145932836) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 1044931881714122790) (lf 4630683653)) (node (lf 3691372583) (lf 117657945423896) (lf 3691372583) (lf 3691372583)) (node (lf 55531042054213) (lf 9371909859828724056118) (lf 55531042054213) (lf 55531042054213)) (node (lf 8929278100447367282850) (lf 1130533263338471512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774704907278172292) (lf 3440993) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015240155303) (lf 9371900838335818137628) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730823) (lf 1130484879457419272) (lf 16040730823) (lf 16040730823)) (node (lf 59930564993069) (lf 1044931879700856840) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7822122132367603810436) (lf 13087506460) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633258007) (lf 9371729710346070769708) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 1130504671472320532) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896979) (lf 8560117990604973473806) (lf 7986896979) (lf 7986896979))) (node (node (lf 119307280490633) (lf 15033172035) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 8855392014166615818286) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 12349472824) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 1044936280431722552) (lf 2617368583)) (node (lf 7046750217) (lf 6420241642551826022428) (lf 7046750217) (lf 7046750217)) (node (lf 12027736550504384708614) (lf 116561118134336) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 6789032397843495747592) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745353871) (lf 3211631) (lf 11745353871) (lf 11745353871)) (node (lf 132503030849709) (lf 783713201681711134) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 1130517864806744072) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 8560181037701221892104) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517546408279848181778) (lf 954870335063883822) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 135801968320663) (lf 864785691555921964) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 1130494776001740822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547861) (lf 135249863294996) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478020865789331144716) (lf 7822131139562495524888) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559197) (lf 8265006135112823734324) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 138001864065092) (lf 1826911) (lf 1826911)) (node (lf 1843393) (lf 130854232637496) (lf 1843393) (lf 1843393)))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 1062968271127281752) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 810733699665920028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 1080981565829988424) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 90169080578056) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 3277175) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 9371765731446508404766) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 138000521592844) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 114358605185036) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532423) (lf 963875879145463872) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639449) (lf 9371900847131911159852) (lf 3825639449) (lf 3825639449)) (node (lf 12691760790363645214744) (lf 11141341222) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783975) (lf 118757322850326) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777399830) (lf 98966247473176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 8265096207105371308084) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 1130534360702631992) (lf 17114587295) (lf 17114587295)) (node (lf 3490055) (lf 130855843250256) (lf 3490055) (lf 3490055))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 828759099465728036) (lf 1204363)) (node (lf 55528894275589) (lf 10201137176) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953526449) (lf 1144014369366540342) (lf 12953526449) (lf 12953526449)) (node (lf 1925349) (lf 1130533262130511942) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 8781623064364780814404) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 1080949679992668188) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 131955623329876) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 792724803009429512) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283283) (lf 1080971123154092056) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 9371900839435329765406) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 1130522263255973902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177961) (lf 114358739402766) (lf 16175177961) (lf 16175177961))) (node (node (lf 10330428896601853558792) (lf 1080980471888609364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1007679) (lf 105564793733166) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 15838961772) (lf 680011) (lf 680011)) (node (lf 2007257) (lf 127554355527716) (lf 2007257) (lf 2007257)))) (node (node (node (lf 11074084997) (lf 3506477) (lf 7969822193439333613606) (lf 11074084997)) (node (lf 100617059360903) (lf 9372026936926361485336) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 139650191573046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1130533264412213352) (lf 7047258181) (lf 7047258181))) (node (node (lf 94568470126724) (lf 3539297) (lf 94568470126724) (lf 94568470126724)) (node (lf 131404458762415) (lf 131951865233436) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040681671) (lf 16845438984) (lf 16040681671) (lf 16040681671)) (node (lf 13429734148749317144620) (lf 7231952413996934955016) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822230220957885309060) (lf 963857187447529502) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 810742496027377708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1130517865612050452) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 792716007721582612) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667668) (lf 1144046259834699888) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056363) (lf 123156980039726) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1130504672680280102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902398014) (lf 14496956504) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 891820490170613828) (lf 4765048839)) (node (lf 7046897673) (lf 774704902915325980) (lf 7046897673) (lf 7046897673)) (node (lf 44535120453701) (lf 123158187999296) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 6124958618387998687240) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435940873) (lf 3375473) (lf 5435940873) (lf 5435940873)) (node (lf 1080969475564880044) (lf 9371729702649489375262) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510223437) (lf 1130531058946473992) (lf 6510223437) (lf 6510223437)) (node (lf 16175194347) (lf 8707800026287440527368) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615582834835) (lf 954870335466537012) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 9371810775139363586092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 972862741730230294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1062946279015677972) (lf 2023543) (lf 2023543))) (node (node (lf 103914386137229) (lf 7822194189957278826520) (lf 103914386137229) (lf 103914386137229)) (node (lf 864795044384964764) (lf 98961147363380) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8523604055) (lf 138004279984232) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 118760409858116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4899151881) (lf 3195211) (lf 1099008063262589036) (lf 4899151881)) (node (lf 11068532865973856059428) (lf 98966515908636) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333810761) (lf 1144037459110920264) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 107761266884616) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 8855301933377975222302) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 1130511268005314572) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946281) (lf 134149814779916) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7895918115861830975622) (lf 13086851144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 131952938975276) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764505) (lf 2056368) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577781943) (lf 792724803948953622) (lf 16577781943) (lf 16577781943))) (node (node (lf 999886538786652302) (lf 7896026202248525037592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 117659824472116) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348696) (lf 1130512371275055172) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 129756868477016) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286739) (lf 3277077) (lf 134155988795496) (lf 286739)) (node (lf 319523) (lf 864774696439644184) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 864791188845625398) (lf 17114325151) (lf 17114325151)) (node (lf 15101321433) (lf 1130531062973005892) (lf 15101321433) (lf 15101321433))) (node (node (lf 9195012228) (lf 3457357) (lf 8560181064089500958776) (lf 9195012228)) (node (lf 97318390292621) (lf 8264961085922410414108) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135164195684672269221896) (lf 14227767372) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 129751499767816) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465157) (lf 3408255) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337380) (lf 1080950779504295966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 1130531059214909452) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657386792662138960) (lf 1062946278478807052) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1253401) (lf 589891) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 9371756733043346669614) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493337) (lf 13154607172) (lf 123709622493337) (lf 123709622493337)) (node (lf 9372058511608756486326) (lf 7674728322658879438870) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 8560118002699601379364) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 10201169944) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 1144014369366573110) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1130531063778312272) (lf 1990887) (lf 1990887))) (node (node (lf 3020136461) (lf 3391835) (lf 8707836089169320017990) (lf 3020136461)) (node (lf 11142112669538808283150) (lf 1080949679992700956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827885064449117683724) (lf 131956428636256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 8560036922513145774088) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108257235077) (lf 819740898585133084) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 9371954882630858309662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 698140415546802196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507057660081) (lf 8560036925811680657422) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84122774184073) (lf 1080981571400237142) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 1144009971320029230) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 16846340214) (lf 2056413) (lf 2056413)) (node (lf 1908953) (lf 101166210285606) (lf 1908953) (lf 1908953)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 1035927981061849222) (lf 7084261378811794538524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125357547602052) (lf 1144019866924679232) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852564549) (lf 1130534364192292972) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 3342691) (lf 25840603750411) (lf 25840603750411)) (node (lf 7010555477762724118670) (lf 6715389548831227346974) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159878) (lf 138000521560072) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1080994218402152620) (lf 9002839845076273135624) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 47830836387863) (lf 864785690750451747) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 9371756731943835041836) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1130534358286712852) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675403390463279188) (lf 107762072190996) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 237595) (lf 7084252369413516525592) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 1130522264866586662) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 16510222454) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 936857585956028486) (lf 13355786375)) (node (lf 3154485291) (lf 783712102170083356) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 131948912148552) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 792714907404632072) (lf 7449944167) (lf 7449944167))) (node (node (lf 149538950201352) (lf 3195253) (lf 149538950201352) (lf 149538950201352)) (node (lf 1466419) (lf 8855247890182446678046) (lf 1466419) (lf 1466419)) (node (lf 7584096337) (lf 1130537656016338952) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735727) (lf 792711609138135052) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615582834823) (lf 954870335600754742) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 954857684640301100) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 1130534358420930582) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 8560117993903508357140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282651873428) (lf 95667712540696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523358271) (lf 12080185396) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 1130511270958104632) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 114362497499206) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 135256305746036) (lf 1204357)) (node (lf 1368227) (lf 105563317338136) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 8265006136212335362102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101272273) (lf 1107993270875504708) (lf 15101272273) (lf 15101272273))) (node (node (lf 1006739467) (lf 3391829) (lf 7674737355146901635140) (lf 1006739467)) (node (lf 97318390243469) (lf 7822284264148849655836) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1144037459110920268) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 963857187447865374) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 698139315632504846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 9002839847275296391180) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31337759301641) (lf 131954482479180) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 8264961095818015064110) (lf 516157) (lf 516157)) (node (lf 778333) (lf 13959913552) (lf 778333) (lf 778333)) (node (lf 2023657) (lf 91270471270436) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 882802295128490022) (lf 1409392645)) (node (lf 1026919682161262724) (lf 116558433779736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1130538760359821392) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 3318163) (lf 9076770976141740277840) (lf 42334217805837)) (node (lf 11142328850567594819598) (lf 8265096193911231774748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040730827) (lf 1130480481410842632) (lf 16040730827) (lf 16040730827)) (node (lf 16040943787) (lf 891809492369981448) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136348821) (lf 963856087935901724) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508519) (lf 783720898263105580) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 1130493676355878932) (lf 48934106488855) (lf 48934106488855)) (node (lf 16174948529) (lf 1062946278613024782) (lf 16174948529) (lf 16174948529))) (node (node (lf 119307280507017) (lf 1144031966183538774) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 11677564974) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 882795697320525860) (lf 2056415) (lf 2056415)) (node (lf 1108019664322756792) (lf 118758396592166) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 891813893100847160) (lf 1006706695)) (node (lf 7046750245) (lf 8264852999531353325596) (lf 7046750245) (lf 7046750245)) (node (lf 12027736550504451858498) (lf 1144019866924712000) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906709733) (lf 76974940848136) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911367) (lf 3309929) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 94568603549726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065127054) (lf 1130511267736879112) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1957999) (lf 8560172030501967134728) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327047) (lf 11543273516) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 10403102742) (lf 135804653068487) (lf 135804653068487)) (node (lf 1675403389523623988) (lf 127553281785876) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1269907) (lf 9371648634557661675544) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 864790089602433076) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1130537658029604902) (lf 15101304989) (lf 15101304989)) (node (lf 17114734785) (lf 118759604551736) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 1044949474571255888) (lf 11208417415)) (node (lf 15772000427) (lf 9371729701549977747484) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 1008922871206674504) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 7231799291609604079624) (lf 7986864231) (lf 7986864231))) (node (node (lf 10134659219) (lf 3211639) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 819741998700740638) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 698139315498287116) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 11812306956) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532435) (lf 12214362166) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 1144008871808434220) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332377) (lf 1130538756467507222) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783987) (lf 107762206408726) (lf 17114783987) (lf 17114783987))) (node (node (lf 34636696838159) (lf 810731500642664472) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 1080962874132234292) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 1044936279022436408) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 118761215164496) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 7969741127546529169444) (lf 1204359)) (node (lf 3557138469) (lf 963853888912949272) (lf 3557138469) (lf 3557138469)) (node (lf 175926223011896) (lf 963870381587365942) (lf 175926223011896) (lf 175926223011896)) (node (lf 942187) (lf 1130522267014070342) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3424599) (lf 8560226106682844512324) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 85767007830044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 117661971955796) (lf 1663115) (lf 1663115)) (node (lf 7584161865) (lf 7969732104954111623176) (lf 7584161865) (lf 7584161865))) (node (node (lf 117108257235091) (lf 83567715835928) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 7896161313535881281566) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 882790748645785614) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194321) (lf 11812323342) (lf 16175194321) (lf 16175194321))) (node (node (lf 48929945329673) (lf 139651063988300) (lf 48929945329673) (lf 48929945329673)) (node (lf 516147) (lf 864786791067549742) (lf 516147) (lf 516147)) (node (lf 778315) (lf 16846094424) (lf 778315) (lf 778315)) (node (lf 16577798329) (lf 108862657576996) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 1098975077242667046) (lf 4630814725)) (node (lf 3154436103) (lf 9371909843336049639448) (lf 3154436103) (lf 3154436103)) (node (lf 55531042086981) (lf 123157516910646) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1130534362850115672) (lf 1876069) (lf 1876069))) (node (node (lf 85771370446980) (lf 3473761) (lf 85771370446980) (lf 85771370446980)) (node (lf 97318524477583) (lf 117658213859356) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027382927) (lf 698140414741495816) (lf 14027382927) (lf 14027382927)) (node (lf 62129722662989) (lf 1062946278210371592) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7822230220957885309074) (lf 864777994370547742) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 6715425585324827770924) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 882790749048438804) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 9002839848374808018958) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007049) (lf 15033983072) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466523) (lf 116559910174766) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1130537657895387172) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 13154779204) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 1062950678941237304) (lf 4764852231)) (node (lf 3825508361) (lf 6641602571436743295004) (lf 3825508361) (lf 3825508361)) (node (lf 15503909063) (lf 9371900858127027437632) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 7674476113383164837896) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3244399) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132504104607919) (lf 8264925058224903012382) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418185) (lf 972862740790706184) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324271) (lf 8707754990291166740488) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84023517546404981246148614) (lf 11677319203) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 7822284272944942678060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 138000521674774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 828759098391986196) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478164980977407000588) (lf 8264852997332330070040) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 8855301945472603127860) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 138001998282822) (lf 6510338135) (lf 6510338135)) (node (lf 139654084690112) (lf 135252279214136) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 1122313) (lf 3293511) (lf 1062977067220303976) (lf 1122313)) (node (lf 1417261) (lf 810733699934355484) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 14362001480) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 91268592222216) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 3309943) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 864777994974527518) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 828747552983023628) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 118756651761676) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782210711) (lf 12885426211) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543129) (lf 117659287601196) (lf 4362543129) (lf 4362543129)) (node (lf 12691792317210304249880) (lf 16845684774) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17114783959) (lf 127553416003606) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551960982613777399822) (lf 9371756720948718764056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 116560312827956) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 1130537659237564472) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 134154378182736) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335435) (lf 3522845) (lf 1044931881579905060) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 1143997876692123672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 954863182198439990) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 1130534361642156102) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3211609) (lf 9076770969544670511172) (lf 1155085)) (node (lf 8707709974640019669132) (lf 10469572636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 139652204838996) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957033582820) (lf 6789149491433807593480) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 86321931657349) (lf 10201096216) (lf 86321931657349) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 8265105202209998159902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 1044920335231418382) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 118756785979406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573011789929414664) (lf 14227767363) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 417835) (lf 9371810776238875213870) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 16846258284) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2007225) (lf 129753378816036) (lf 2007225) (lf 2007225)))) (node (node (node (lf 13221568645) (lf 3522861) (lf 8560118003799113007142) (lf 13221568645)) (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 105558217130048) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1130534363923857512) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 9372026939125384740892) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624729743) (lf 738675560167014408) (lf 13624729743) (lf 13624729743)) (node (lf 110016382146554406048989228) (lf 7305739390291907379208) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 963877533244899358) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 7822230229749414133804) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 1130522263658627092) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 7674521155976508391444) (lf 16309182643) (lf 16309182643))) (node (node (lf 7969822186296669536392) (lf 17046683715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056347) (lf 9371954891426951331886) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 1130511269750145062) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 15570698344) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 79187223900077411688054791) (lf 3473729) (lf 936856486444400708) (lf 79187223900077411688054791)) (node (lf 1333096278577676296) (lf 7822194192156302082076) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 48933166964805) (lf 9371954901322555981888) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 792711608869699592) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435924489) (lf 3408241) (lf 5435924489) (lf 5435924489)) (node (lf 131953275027628) (lf 6715425577628246376478) (lf 131953275027628) (lf 131953275027628)) (node (lf 7583965261) (lf 1130533257969762312) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090799) (lf 8560262102494514708488) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118207768879251) (lf 12080144436) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 94563100852268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1130522263792844822) (lf 1777753) (lf 1777753)) (node (lf 69826975260759) (lf 7231952420594004721684) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 121506572181645) (lf 94568200896536) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 954862082686779444) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 138004548419692) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 127556503011396) (lf 3219847) (lf 3219847)))) (node (node (node (lf 598025) (lf 3244363) (lf 7305793459875714990136) (lf 598025)) (node (lf 11068532857727317475340) (lf 9371756723147742019612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933703852041) (lf 16107044936) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 108860778528776) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864357) (lf 105563719991326) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 1130517865075179532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946257) (lf 135249326424076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551489900690) (lf 116561319460936) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 9372026947921477763116) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272279) (lf 12348489755) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 828759098526203926) (lf 16577650871) (lf 16577650871))) (node (node (lf 999903581552459926) (lf 8264961083723387158552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 123157382692916) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 1130517868833275972) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490065) (lf 134154915053656) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 135255500439656) (lf 77978150488493595035746308)) (node (lf 352291) (lf 7822284261949826400280) (lf 352291) (lf 352291)) (node (lf 9371810785588483047582) (lf 864791189114060854) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709890961617) (lf 1130533261996294212) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 83572078723204) (lf 3490125) (lf 7969930289725995352120) (lf 83572078723204)) (node (lf 130304007577771) (lf 100066027552796) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754491495030974873608) (lf 1144030862041055308) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577781927) (lf 130851011411976) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 10603790366) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1130533258238197772) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921232) (lf 7231952416195958210572) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 13745439023113) (lf 1597512) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 7084369475098456277038) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 16845930564) (lf 14564368537) (lf 14564368537)) (node (lf 2023669) (lf 8560172038198548529174) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1089541) (lf 3490079) (lf 9002839860469435924516) (lf 1089541)) (node (lf 810742502000967812) (lf 1143997876692156440) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 8265096208204882935862) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1130533262801600592) (lf 1892547) (lf 1892547))) (node (node (lf 5167620109) (lf 3440987) (lf 8707908146763358076998) (lf 5167620109)) (node (lf 11142328850567594852390) (lf 10469605404) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947084) (lf 139653010145376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 9002758780282980319240) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 107212853280796) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 131951999451166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1130485979774369812) (lf 1761367) (lf 1761367)) (node (lf 16175145169) (lf 828759097989333006) (lf 16175145169) (lf 16175145169))) (node (node (lf 101715094462613) (lf 14362001475) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 954858784151928878) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 747687708499165220) (lf 1810587) (lf 1810587)) (node (lf 1908921) (lf 107763280150566) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 8707800042780114944038) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 711654507863588892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 954868679756578880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 1130537662727225452) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911371) (lf 3506533) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 7084324430306089467934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 999913480043151502) (lf 828747552714588168) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 131957302050988) (lf 7305793433487435923464) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 47832447000599) (lf 94562832187427) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 7084369473998944649260) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 1098963531162615828) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675403390463279156) (lf 108861583835156) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 253979) (lf 702645109585575960) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 100067638165556) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 1044926383417786406) (lf 6241820701) (lf 6241820701)) (node (lf 2089201) (lf 107764488110136) (lf 2089201) (lf 2089201)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 972886382975057990) (lf 10134610055)) (node (lf 7181033515) (lf 7822203199355556839452) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 622664) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 7674512142180183867400) (lf 7986815079) (lf 7986815079))) (node (node (lf 149538950184968) (lf 3277173) (lf 149538950184968) (lf 149538950184968)) (node (lf 3691421747) (lf 98966650126366) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 1107970729612066824) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 81373255860236) (lf 16175194287) (lf 16175194287))) (node (node (lf 118207768879239) (lf 963870386754863158) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 1008900880974053420) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 1098963531296833558) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086116386258998) (lf 90170020102166) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 990895282651873420) (lf 9371729699350954491928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 1144013269854912564) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 1130512370469748792) (lf 15101321375) (lf 15101321375)) (node (lf 3318163) (lf 118760544075846) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 792724804888477732) (lf 1335429)) (node (lf 1400995) (lf 9371810764144247308312) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 105565330604086) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714764496) (lf 1130538759554515012) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2885804043) (lf 3424597) (lf 7969885260326791331908) (lf 2885804043)) (node (lf 130304007577765) (lf 8265006121918684200988) (lf 130304007577765) (lf 130304007577765)) (node (lf 7181279307) (lf 16107044940) (lf 7181279307) (lf 7181279307)) (node (lf 7584161895) (lf 792723703497785352) (lf 7584161895) (lf 7584161895))) (node (node (lf 83418980840616371656237060) (lf 117660831105059) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447589) (lf 1008893184392658974) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 1130485979371716622) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194345) (lf 81373390077966) (lf 16175194345) (lf 16175194345))) (node (node (lf 48929945346057) (lf 622627) (lf 48929945346057) (lf 48929945346057)) (node (lf 499755) (lf 100067235512366) (lf 499755) (lf 499755)) (node (lf 761939) (lf 16846028880) (lf 761939) (lf 761939)) (node (lf 2023641) (lf 11812503588) (lf 2023641) (lf 2023641)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 936845490657034278) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 9371900836136794882072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 8855401025763917086774) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1044953871208480856) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049483) (lf 3375457) (lf 8707908156658962727000) (lf 95118293049483)) (node (lf 97318524510375) (lf 8855392004271011168284) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027415695) (lf 698136016694919176) (lf 14027415695) (lf 14027415695)) (node (lf 9224444023324234301610) (lf 936845488643768328) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283269) (lf 1080971123422527516) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508503) (lf 7822203208151649861676) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 1130494775867523092) (lf 65426915254295) (lf 65426915254295)) (node (lf 8892402629997261095088) (lf 7231952417295469838350) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 119309428007063) (lf 15033172003) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 1144009971320061998) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 1130511269615927332) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 127554489745446) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764803079) (lf 3473719) (lf 936849889374634040) (lf 4764803079)) (node (lf 3825524745) (lf 8855148809891132719132) (lf 3825524745) (lf 3825524745)) (node (lf 12027736542807803314182) (lf 7896161332227578953792) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 6124949611188743929864) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480967) (lf 3195245) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 9371720695450234617886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770662473870) (lf 891797947497889800) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826572574827) (lf 7674737322161552801800) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 47830836371463) (lf 13087637548) (lf 47830836371463) (lf 47830836371463)) (node (lf 100617327796375) (lf 9371765739143089799212) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 10067337238) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662549) (lf 129752305074196) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269899) (lf 6420178589958019465240) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 7822284277342989189172) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 1130538757541249062) (lf 14832803997) (lf 14832803997)) (node (lf 1974497) (lf 127555697705016) (lf 1974497) (lf 1974497)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 1062963873080770640) (lf 13355901063)) (node (lf 11745452171) (lf 6715425576528734748700) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 14227767368) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 7674521149379438624776) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013707411) (lf 3228023) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 1130484879725854732) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114718439) (lf 101164465455116) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782145171) (lf 13087719478) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 8855392013067104190508) (lf 4362543157) (lf 4362543157)) (node (lf 48933972287513) (lf 11007123492) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577880279) (lf 108861718052886) (lf 16577880279) (lf 16577880279))) (node (node (lf 10551816850382935736334) (lf 7822230218754297856024) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341871) (lf 12080218164) (lf 8523341871) (lf 8523341871)) (node (lf 2089183) (lf 1130531062167699512) (lf 2089183) (lf 2089183)) (node (lf 3514795) (lf 127557308317776) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 8560036937906308562980) (lf 1335431)) (node (lf 29140078338053) (lf 1008889885857742872) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691389105) (lf 1008906378532159542) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3473751) (lf 8560262135479863541828) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 954848888547246108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551710733) (lf 9371909876321398472788) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282160193960349040712) (lf 8560027915313891016712) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516339626131) (lf 83567716098072) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 8855392005370522796062) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 1130511268139532302) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194289) (lf 101164599672846) (lf 16175194289) (lf 16175194289))) (node (node (lf 48932092846101) (lf 963886874261880867) (lf 48932092846101) (lf 48932092846101)) (node (lf 516139) (lf 8265006131814288850990) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 15570526312) (lf 1007711) (lf 1007711)) (node (lf 16577667257) (lf 114360215797796) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 1107982276497424422) (lf 9463472261)) (node (lf 3691307015) (lf 123155503644696) (lf 3691307015) (lf 3691307015)) (node (lf 46734412128261) (lf 9371954895824997842998) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 1130537661385048152) (lf 7315726437) (lf 7315726437))) (node (node (lf 94567463469188) (lf 3490145) (lf 94567463469188) (lf 94567463469188)) (node (lf 131403519221927) (lf 123155772080156) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845521) (lf 1130485978969063432) (lf 16040845521) (lf 16040845521)) (node (lf 62129722466349) (lf 1071953477465128968) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230218758660702340) (lf 107212987531294) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 7084360466799689891884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 1130511268542185492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 7969876223440722624526) (lf 16443662515) (lf 16443662515))) (node (node (lf 828746454143238280) (lf 16107044931) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056371) (lf 9371900848231422787630) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 138000521805862) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 13288996934) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 1071957878195994680) (lf 2617434119)) (node (lf 7046897701) (lf 6715389547731715719196) (lf 7046897701) (lf 7046897701)) (node (lf 14430036103) (lf 117660629778496) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 8559919828922833928200) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739465) (lf 3285391) (lf 1006739465) (lf 1006739465)) (node (lf 132504104607917) (lf 8855220868584682405918) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436448841) (lf 1130522262853320712) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666995246) (lf 7969930263337716285448) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84023517546408279848181766) (lf 11677491246) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 7896071249239915102252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 882790749182656534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443416757) (lf 936845489449074708) (lf 16443416757) (lf 16443416757))) (node (node (lf 10478164998020038606868) (lf 86871619387416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 105565196386356) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 138002669371472) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 108864805060676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899020805) (lf 3424585) (lf 1071984266475061352) (lf 4899020805)) (node (lf 59926403915789) (lf 7822230220953321111580) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 1144031961552699464) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 11812274184) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161436819) (lf 3342711) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 7822284265248361283614) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 1130504670935449612) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 127552744914956) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782145159) (lf 12885450816) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 9371909854331165917228) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509781) (lf 1441947) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114783927) (lf 134150485868566) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014031999119) (lf 7084369463003828371480) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 9371900851529957670964) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 1130538758749208632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408145) (lf 135253889826896) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597579) (lf 3359007) (lf 1062946280089419812) (lf 1597579)) (node (lf 99517413499013) (lf 954846689524023320) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 963870381587398710) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 1130537660177088582) (lf 1876163) (lf 1876163))) (node (node (lf 1946263563) (lf 3277145) (lf 7969930297422576746566) (lf 1946263563)) (node (lf 8707709976289488437388) (lf 1144000075715379228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 123159664394326) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 7231871349203642138632) (lf 1925227) (lf 1925227))) (node (node (lf 99516339658901) (lf 13087473688) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 117658348077086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 1130531059349127182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 127552879132686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573028832560988180) (lf 14228676692) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94905178124558540946620442) (lf 95662612480046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 16846274670) (lf 1827037) (lf 1827037)) (node (lf 16443580633) (lf 134151425392676) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 8781478932684030279718) (lf 10000375941)) (node (lf 819750800901554310) (lf 6346391615862070296604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377182341) (lf 954868679756546112) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852630117) (lf 1130537662458789992) (lf 7852630117) (lf 7852630117))) (node (node (lf 2080497675) (lf 3195235) (lf 2080497675) (lf 2080497675)) (node (lf 96218744414351) (lf 139648446742556) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 1130493675550572552) (lf 16040681615) (lf 16040681615)) (node (lf 132507057873069) (lf 7674674271766769500168) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 17044108140563) (lf 10603749406) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407757334) (lf 8264952087519248678956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881991) (lf 1044920335634071572) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056519836713138) (lf 90169885884436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878684850667656) (lf 17047249022) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9224227824150015983770) (lf 131953073193006) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1130512369261789222) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 15839133804) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 972885283463430212) (lf 9597689991)) (node (lf 1333122668064718856) (lf 94568469331996) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 57729259987013) (lf 131954281152576) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 6789041405042750504968) (lf 15369543845) (lf 15369543845))) (node (node (lf 149534520999944) (lf 3457393) (lf 149534520999944) (lf 149534520999944)) (node (lf 1080969475564880044) (lf 810734799177547806) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192777) (lf 1071941932593037320) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 8707836055084459556872) (lf 16175194343) (lf 16175194343))) (node (node (lf 87421443301511) (lf 13087703092) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 954857684640268332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1044920335768289302) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260727) (lf 7305739396888977145876) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 121508719730837) (lf 7084333434206809341976) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592311) (lf 963869282075738164) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 138004682637422) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 129755526299716) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4899151881) (lf 3293515) (lf 7674728341350577111096) (lf 4899151881)) (node (lf 11068532865973856059404) (lf 7084369465202851627036) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874249) (lf 17046683720) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 114358336749576) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864341) (lf 9371810767442782191646) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 972862741059141644) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 6789149493632830849036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026202252887867526) (lf 117660831105096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 139649520484396) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509721) (lf 12349300792) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310421687) (lf 972874286602321942) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 999903581552459918) (lf 100065759117336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325175) (lf 9371954894725486215220) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457315920) (lf 972885282054144068) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522833) (lf 135254426697816) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p35824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ea337c66f089d0a1e1588287012e09ca3b6c76d0c65481e02791f6a40b215447b486b91fa22fc30b47e78fce21aa901c8710f8548061a58244a3ff1084015843aa29b069c8a644478852111a3b5c7fd10411d9e13883be8c271dac3098766a3fb00ac2ac4447808e111a8fdc67d22b947e61068244a3ef108c338852b08a147d60da8088a3e710142f981fca3e3445c43851ef90ea47bc34b47d98fb22192315c62b0ded15062a0853d0b7547be45688cca3db461c464455988421914280843a8aaf155c2d48558a3d715ec8f4c4f10aa91cd639a865b0c65479e281843a8a2b196c28a882aa1bf10a486f51e58ce214cc22851e3835a460a1aec68500ca11621adc35b07560d728f0c0372365477e006800902f1202e004817a864f235c4054323864e0e8c19151dd838e1ebc2eb83f10f7643340f951db8b961784307511580e244528ecc1630bda15528ebc1210b9e147a8eacbd723a70f0c1e28b42a3a300dc0408013016d06060c08f43032a3f320c0c19303323d2a0bec181002a05f28e7d1cf23a23e6c12a8fcea3a3096412d8f90a39f3a0c73c82571ce53a267318e89060239ca8e6c20b0082089a8e5c3e30bb245e24fbc37306ca0dbc4fb46cb8d963d2c7e681891ee51b2e3658f4303223ce2365c19703163daa363c0ed0261186e365861b0d8d20e6470883881331334262809901a920f6431883ca393099415551c78cbe08ba8e2c0910165470e0648024a3830fec1aa51bf81da05ea8dec6190c361bda8d8c5ad098d436e15587af21b520de8d88836a37703b409b51b9825a0c828dbc09101a946d62f485baa367024405b51b191fe24128d3c119234d091e1068687048d12a61fa84a8a35b167c8d651af8bc6183c8d6c5a3098946ae19d91a9920e213647c884ca34f173c20a51a5852e0a7c13580b4a24b100489241e78392079a8d1c5e70c1d468604880b489e713cc39f519f9196467647e88e4a337083c135802490df0fd420e47d98fb221bc2275199802e18ca3e1c675089f108c22742bb85761f0c37b48e791ae239a8cbc2eb077d46560d69170a327011c09951918d06018c121518f84d20b128c6cdf505f63522447c8f9111d462e37a80d5098d20ae214803d088d1ce631987b30e7216ea10ec203105608728c4c3e1081910e62108438889b108c226518791f621ba8c2cf8f1f7a09347d1518380c2020a8c0c071098d45fe210863b08e210e28bec5e30c1d45ee134809701a902ee0b185ed040102e605c800b017543861fe90e0a2f345cc2fd5177838e0fa40a181f2a2eb17f48b9c4110b2322dc45c885e83fb072c0fe44a984d20b4416544a5894a164425441ff8a6e1fac411413b8b4e167c0ff4135826a003409d408b841600ec32e8315045902260458009011145c603080888fbb011c22147db800e1f743ed516f812a02da8b6c5fd0f7a45ae86588aea20f0b4488351699166203e47c880ea2cf100c3e251658ca211028b1c6530d3945861068242a2bb08348ae51438856450a8afc20d0d12090a8aec3490489456e1ac855505d613c409c5159841a19f41215157812e0afc06a515585e60efa8a9c7570f594546215867b08b1453e1758356913f011c09b47e38fc6227c2b9512b839244aa8a6c0ed02fd1f163d887c4a297083411f48e98852111a224c6570891200e47e880291a323ec46847e78fce23a2258c4ab096215242dd51498cbe012422251478e560b828a2c5270ae5450e2a28458a283140c509513f81de0efa04dc1cf01350abe15982af077d44f646b889ea25716ec1d481e88fe320a42fe87f11175207e895881ea2771b3416551398f62091c34186870f8944de3438244a26b0834123513381e605e2898c0ed02f143062e690c0a25f034c165512d87b20792895c903115d44a609581190049049608a8125004907962e781e4a24f12e42618fe4a24b17c40e580d303fd448e1068689048d44863e4911f8f96316a888c1c922214476086911b90d2201646b8804a2331734553511791fa219a88ac689048922464818890a2271ff4458489991fe20da44ac8b911311fae3f58894a2230f4c0f3482b90d622b4415510f8ae6219c47e889ca18f185c8638864a21b219c47e88caa217236c381510984d20b1a480c2151f21237e38288db9202240c46d47ed8fda237a883c3d1083944161c190c8a2070d7c880c3b3059d43fe1078211077d43f6134829aa1f709347d050e587be439287cc7ed0ff6038a40ac8590ffb23fc40a47ef8fde1ff287bc859108f23fc42350f5885a10bc2dd50f389da14da878c2eb21d943be1e38a9ca1db09a41ea83bea1d70f5c08f8414a1d30f54170829aa1cf079c0f183d7026d4396173833aa1c7049c0e050e1839605840fe50df8cb6111a86ec90d081a21863f88860917b1f6445e8616a1b71ef486cc90910832384420483f920620fa86bc0ed004943560e581fea1a713c428f50d190ae433e481881ea19b242c413c8b9104d432e4818900a1930f3c20e50c791f622f2862c411218724044818856a1830f640f350bf87c242f61e381c50822029442f81d910371fbc40d50bb838a02940ec90b981c642de40a88ff0fed07960e4812103c910560e481e4882710541c68412a16b07142e183c703ad18060e385d907c607ca2ffc6010b1a17fa859c36b07be104a858c4930989) (ReplayFast.packedGroup 6 0x49bc86f4ba187a61052581c3f703f1230e7889273217645c47cb84c91186497458180c324c62e8463886e709ca31ca93bc3fd03f12c0e9318b02a1bf06d486f527585da03e2939d25b24e30194935c037010942ee7cb90bb24d549be0318084a4db0bc407c48fd91fa406a935d26b1f2a116c7c9526b80ca45447c984711f351f6633487d8a3230adc8c8526987020d6a933c5e703f549964648696a4c73e547cc852d1ecd437e7c68f9104a23e6a28cc51921bd4986032925ea1cb01948a850bb807a439432888e90b0e497c03290bb1f2d497e01e8084a4b317cc10050e59f2e496403290e4a4b33e5c872803d22e23e5c22c835d0c3223a492f81b524b1440e1fd9102a4bf161c0dd85190f5949762f881faa2e345c401b925b9f2e3c4406c8ee8a33f1a0422c5171a33e01848b88f90a4b33e6c23d8f98a3cb126c8bf519f80c23e5c04391e3034a467c8a884c9248e42ec89c867723ca4916387869ca3cb3cfc7cc83610ca2193c7c9851d06463e7c28182ff17b9467e7cd91e50992467c47c8f8ea3cf195c22251e5918a3e6c8cfc2511f1945b607688d6a27316a42d884c6a1cf1254012474ba33e1d2a872cf9b08ca3e5285dcf9908c63e5216dc71705b51ae626686b891e323c450c49038bce435247fc5cd03c523f680e8251201d23ee8be85e324a123e615b88f38d064582478c7d1140523862f8840521a9235e0bd817f07fa233e2f890d4918f235436b48c58d121162461d17d0bc64912403c18b100d2306214916c847f01b411f48b98392439a45bc3cd217522b61069138915700dc04048a98cee233a39ac4290e69229e21191e485771c5c15d41d7838a075a0f7c1c703dd07d60e381f483b307140ec41d3838a074a0eac1c503a910f6210843c914b0d8c87241f3838e07ca0f8c1c703e108e610282388f731ebc3dc47bf8f5e1efa3ddc7af0f75114e21184528f7b1ebc3de486388ea479a414c86310512076431881c8fff218c3ff48539172214a02ec8b900b9221e45c88b690ab22e44434811917220423f4c8550fd11f8645687e08fcb22b43f24875915a21d2442c8e1110921e647088789067238441947fb91c21fea43bc8f910ed212647c8848908b23fc422439f91fe0e7a441c8ff110521ee481887a9097240c42542e991ae0ba2451c8d711e51246478849089df23f427747f391fa1fca3ebc8fb0fad192e463864a8c2f231430b488b9186185a43fc8c10c2d1676455859c90fb229c2ce487b91461672429c8a90b392116452859c89df222c277449190fa12423f9c87b09211f8643f8490873f214c1cf42e9908a0ba202ec7f300b9001e3f080068fbf1f7c00347d78fae001a3f2c7e5000d1fa63f48006a4270724909466f80aa19ba8d1c5cd2345476e2bb91da86bb10ac1ae520788d6481a8e3c20b238d4646106919089e71ecc27947c380b61f0a05dc1cb01751f7621487dc82770fdc09d510787ea441a224c429089145962149164a2bb01b48ae51638cfa458a8abc06922ad43060e490c081f3073407c473f8f661cfa139c20f04e50906106824083c307240f041e38392078a0f4c1c903d108be105822e845b082c1164229841608a2115c20b0455110e21484428d5f1ed435744598856116217ac21105e913f621784fc844f082c11341fb839607ea100c1cb040107e60e581f8888b10a42224441885211021a9c06d06a5489e2f79226a44b1a1491251fb80da47ea143c20f050d482e034920aa24701c489151498852452211fc20d047e05d406a525789e2154292ac1590049494e03091718356021a14fc1ab22e1090e031820d056a090a14cc299074a0a7a928c5a30995493e373872ea49b1bec34b524b8efa15528f3c03323cd4926215854306b9491e2cf92458b46131a921c657241143c61fd90f0a48322c42fc523f80c64802418c855106148f60d98039226d48ee1a183be812f035416c91b705c2025c391829ca47300f48f152058bd6459a406d205101944de031808686a708341a99136a46f1f6c43852358b62156a919c32f0a663052918c20d06961a1c1204245841a09141218343055d48061069200a45f1424916c8b1111b23fc44651e7884218ec8f346ab902a102a228c42308a110ee210843a850f1aac143522b8cd2113a88ac20d222948a6065802488a314b422851158692445204ac0950b7548063439200a44f1bd48b3454d8362485a2a3c54d0a8d450e03791428a2314442dd44c1898216ea912c42b00de153c22c48e591fa23943a2516d808e111247bc5d722d922fe3be88a0800b19b4350876911da23dc47e8855117e203430b800502a9233e389869c899b23f446744c9899216ac26652238c8a141c3a548d591e22352223c651088d48862f790f4888f145c2234851920621441cf521f81d2062c90ec5030066043290dc6a10d75219e210819710cd23d60d992169143083488a489d8efa0d6a292c1a5010d148629085a10a49219e28180330ae6227445088fd115a219c47a843b0c221da290cc7e70e95485e01c8086a42b1df42ab52138b9e078a908c5b10b561542901c86711fa016c90148078066140c074843b02aa219447d8806a41f16c42a8520988524822188c2a10dad0c261888309077d4836433850311fa22742ba50c78d42431a8a1c67b2285482e15a9158a413010c22245478a8e)) (q (ReplayFast.packedGroup 6 0x1312886c697221a3d9a9dfce171aee1c7c0e781cb27da365c6b98cb900be035416993bf049a35ba9f7ccb927db365c1298d72a7d743442074e179c2e1c946bb4dff88f212046ff515f80e2457a9edc859081538be41c885c9c2f385c386c70d1aed385e2dc85af0995384e00b80190cee4f6a701c7750aa137e66fc8e1708be11d47094df99bf2380c2348dfe9c2f38bc70b53e98cae00f422253c5a78a3612717c45d1c5d4f9e01c8138a7cb10ac26253e3839a073c214803d004918be31786c8a77f00ec9df53e18c9a1a9c9ec53df8efa0d629eec7950aa94f6e32683b50b6a1a9c31987a10f2a1cfa9ecc7090d854f5e32686ad0d394f5628187e2a7a736142308d88a7a30dec19053cf8af611629e6c349030644542a84317839a07242d385b502660c5c098471d8e3a4f2e326869ca793188c36453c785460cb45c44a5994b2029c5ae53c59b12117c6cb4dad9b5a012401e8cbc9b5b332c01d8daca78717649c745438a860d629e0c42b099d4efe0e681cf0456082c30f8024a77b0f8c20747e38a561f8c8fb52a98d1201c495453bb862a08a29dcc0ad03b14ede2f6877d02ea15529dac84d10b54ece2e19316a55f04bc95753b182da05cc01253af8bae1ebc0e285c310894eb613782caa75701e407353a987fa17b40ba81fc98b317542eb8c58a74f170c9c553a587fa05840fc53a38bda058c0fd53a18bda058c0fe539f87fa05c40fc539d8b864e2c88985faa737170c9c591130bf94e6640f85fea72f17fc07193958ffe22ea9c9c07d01cd4e462d885ab0aa94e3e0fa8281903e17ea13ec281071e09f29bcc57b26f14e3686590cf07e24d9c0fa86cd017a133a91ac5e9246a133a8eec75b027a47729c5c3cd014a07629c4c5d70bb22bfa9c3d0951db2118485053858bc215f4307450d89da158c2865383823e0c8a9c0c3c526b508be32e822e859b17a422b84ce85930b341d682c8a6ff17a40ae85810aa94df60909212a6c70f5c9b1537b8eea489a9b4c78326d14de6090851ca6ef173487553758d0e09029b9c09d03c14dc627c80f8a6df00e4042536d80d2452a9b5d225118a0d5a9b4c16906b14d9e1f885df0f794d9624a809aa6c7047c0f053618cb208aa315c6250c5544ee05e913a84f7214441a827aa6bf1964114535d894e16542fb535b84ca09fa8e0c23b23814d663f2888a8d7f1b0435f8632a6af0f943dd531b86de4622946c3f32519225644a853691bb442c3818595263623729aac36f08194d4e36987bca6a30bac190534f8eb604f41ad534d86764d2e8d487baa693049c28f53478b9a430420a803f015e04440125345909a208a9a1c65b08894d063418240a67f21ac438533d8bc64cee273860ea673432c3de533789ea03e299ac24b20654cce1c4841ca6630a54997c65904594cb608f8320a65713c42a9532988aa18ca993c23306714c962bf917ca647049c190532181f60c8298fc6d322154be627e92f8a63b01bc898510ba2161ef298dc883094d4c662f390e0a62f03fc0eb5315864a4c4e1d98296a62304b420a485390a6242a987c7650f754c2e98584a2a61b19f4120530b910a206244ac89512154c2602391e6a1930fcc1bb90c8a60f01141135305827a1d6c1ac53038ca608a2980c5cd03cd4bfe3fd88248aeb140c2ba913d006621a495852fd832e140c019910f08754bee329803b04554be601f8139039207742dd52f78ca2230286bc06721ad03be07782f49e7f141c79f48f380d223ca388c7110d3900a6014847725614bd6020822aa5e7215c20852f18cba08a2977c419077d4bb6328869ca5ab011496a52eb8bda4352974c00904591cde39b82f4a553197c02492a8a5cf011432e831b04594b96021844291d3197c47452e3856a0b72970c0ed062604da96fc315045923a602488e8a5bb443421c453f8a7e14ec2dd52db85120efa96cc65124114b5e02492aa8a33011c28c44c1897a130296ac65325a70c4c11652d18cf61a72967c2eb06b14b360388244a5974b241228619045a08ac1838283055e0efc1a3914aa5930a2c1878226a28f0a0c1df44178572105c8a352c78076478a962c88f10f94b0e32e822ca5830bac1fd8358a57f167c2aa52bd8c3208aa95dc3d521f94ae60ae80f8a56f00ec03192aaa56b194c11551b589e246d2959c5a90c1d4ac6281843aa55f1d5c29052ad80c20212955c67d0ca64aa68fc9161045a43c411552a78cbe08b2952c3d1083a0eb414d52a38e561a72950c65f04554a7e146822aa53b062c94dc4510a5a1f8e3f18872a46f03a4046802d084648dc22852998076089a94bc06501094a562f881fca527017c04052918b3e1312479c2c311e5144e1fe83588a23144c288445180b21142947c7310ab21da44518868a51b0df420e528b8bf62114458528981da227a943c2eb06394a161388632a50716a42d884caa50303e401246ad8c461b0a049c6ad012609ca93fd10d0d2d49f61fb88cea2ff12648bf527b85420b7293cc3ff077d49ce20d871705c1496e3fe90b4a41b18dc3808696862f0c5c28d51e5a41a218a8b8c5f50fa9437e2f990d4a177046c07c4f67805e479279fc645087531ce01e8c718ca21112461c8c301112f7e03280869187230c0da81b324e642ec92d917118e23e543cf83231ece3cfc7cf8bdf05fe3e425efcbdf0a661e4c7d04c71806e) (q (ReplayFast.packedGroup 6 0x176c9874cb5878a102a658c5c7271532be2ef90cf219607cc19787ba872b17241ca42018802034c1004cab8bae17ea619c12d0eae147a617c3d9268d2e2e0a18600962b0ff4175816106f227ee3bb835893f317542e185fa9357340467f85ba932f05d493b41ff83fe07ca4b4c3690825259e0fa92ff01c9252e1eb81e4927717740a281f2925b159c2ff486d8bb21ebc2fe88f7115e1b3486784a9017a07d2433c5fb100345ac3dd47d78abe43ca3b6c3e5263d1c362cf85a90eae4d2234fc16107fa0d52326c3d526260c7a2dcc4dd01c50e5605381d8869b1dcc3b6433f880a496219ec33f072a0cf2086c5050602043218bc63b24fe47f2149c63724990a4601a8649087509ee00c919883db06548a04027804e35da026c0410525009e6cd804d004e36240f68d6f049635ca0f6c64d051e1c7ca018d4c804f3624013408d8a022fd2013c9690b7233541d785a7076a16d466081ed196a009c658818b011a331c6d38355037a0924195940104f636b428e850313f1023665a8cb119aa062c66085af075e0ed42da87950aaa0d7c67383350a5e06e44fd402792d207b465a8cc10b72335438f83b90b5e0ebc1da85b5062e369c3ca855506be339c33983350a5e30bc01389671c26337c3e28c330da62e2c06882ce804f25a43ca8ce70b72335401380471996023434f41ed92d233040f682911b4e0c5e0229400852325a42dc8cd5039a072c3ca92d5034e339c65e867305220ca41a68ccb062e023401a800902f6149c34fc7a1251e338a1a6c1cd0392011c1bd8130852316bc2da81cb226205f4037855083db25a42dc8cd5074e169c1da85b5196207b413d8da7197a1e841928ce30a3e14141808bf484f70124a0041ed92d232c42dc8cd5199602340f687a11b4e50040048789198e33040e683af076a072c1ab8ce703060cb4339852710cd07b604689690b723354658803308423304102871f0c9a338c322855910ca21a447381ed0f2a339c3398731244622f4180869f1b2e32f20f6c969074e0ed46d3832103870a3c981408d92d216e466a845d280e333a026cd9b0b7225a40e681cb0e1a0a44109865928020a3c02293bb0012009c11482f7009a4fb46d68cd919aa32c4671863b08ea4ac42818869100a44f4473921f244632d43988ce7069a05e40c18185228901366cd82910cb20a3c11482f70e1a4eec2dc94010092011429080270012010410989690b5e0ebc2da8d1319ea480447c87c50aaa1f5c0e1804d1a3a34646868d231a2a37fc04691fc8387357c6ab8d251ab635ac6b3863b0052140c3989218809b013406b8cfe809b01342978e411c1a352c31d8029011b446c90f404d838607240e5804d040e08244a5892d127626ac1e681ed0f5e09ea026c04d01ae342a026c04d0a42072c4008d3f1a8e34d46768dff0cce47f4280928f084202344368b1502921fa2400c0d71a06342467c8dff23fa1cc43f347d78b5e16d42aa80271b5a33546588cab196a32bc6738421243e140c074808d00a214bc40089970fad0a4614893dc99eb01a49e5429192d236cc67a8291001201a468880d71bf2340a148c9691b6633d40e493cb1a22035c68182910171344e0e685af0b6a072c0368353279933d612c8d6e8e1b25a43868cf51b8e37b267accc727c63362386c9691b72500414780410e1a1c949718cb91a2633d406b8d0299eb096c06b8cf48e1b36e400488f9280916e64b483a7076a35fc3868da90cb25004147804504520c843cf8db91c2e16e26dccdb919b233041288cc68b7316e46bf8da9280200242d793f29a27347412d8d129b4f369c65e8cc10492331a386cd7f12d21c343d591808e1b0a3c38651818b7216bc6d98e1727e616bc2dc91811b6537e60e481cf1bf11c36386861aa80b16bc2dc8e17099536ce6d9940b19b11f9e3f392229b5336a49ee4d119a3a096468853dd92d232e26cbc28f0d8935fe4b48cb90e4a36a432c9401051e011411482e3070a0e9c1da83210f3e35fc12d8d969b735014a064da9a7ba1eac6c48da79b5209541278da69b5336e41258da8a7bb35bc12c8d969bdb37b412c8da89b8f096c9ee4db3a822371c1258db2a823094c12c8da6a81b37b41298db8a81733041268cbca80b096c1278dc6a7c7095c12d8cbca7bb336412a8db2a7ab05a40dd4d898e3e36229e5c1cf03960ad406a4df9852202ca149c659052608aa6c4c67d279525a66fc89691ae619f46bb8d4d8e3e4f2a4b4cd4d1afe09246c44967839a073c4b38969004937e66a68d7f1b2e095c6c4cd6f281235da6a6c5af0b6a02240c281b1036a06aca0593dd041a48049f18555280a23146fc8d4d1b12364c6948d851b4601649ea54058cfa0e048fc53dd811206ac0da85af0b6a5034a0293dd21c9503e3c58554a81b5014a0580890f2a06ac0da81b1030a497c6a68d731b12364c6948d851b46015c22e93d4a817017c0318065281650166bb9405281235baa05c5af0b72384c267540980765002a03c71f0c9a4b42a02cd73049a365aa01c6230d8950061479360a5bf197496f53ff8f560c829fec65325454fee45484cea7f30ee41d381c9039e02d405c93f780820a5a227c461089d4fd616782dca7e723e42654e17856a01a447c8e16a7e30c4c28f53bf8bbe07d270bc5b90b5e4fc2386c5b90b5e1c3470b8d770e4a4efc15a93f1a2be) (ReplayFast.packedGroup 6 0x4a849df936703e61d6c5dd80bd0d9a04f42ab82d311420b22a3ec163037551b62f488c4a8071d5c2c394028d3f433c41f92a10d3e2c8aa2bc757024e0c8a9c1ccb11931206e05281c5103609e4109831d06460b943ab88511932204c658481b838a20d441d885110360b9465883210eae32626bfc3d51afe0c72874cab7078e0d341f2947c869b43a465390f3069a51b465390e9070e1f1c1719456869b43a4a3689b1136a329c1c3811f28661bd49138787069a515c9c1828f28e951b655b8c3507be51fa3c0c6f10dd61e02874c38721d20bac6538bbb07fe34d43bb83e1193e0d641ab816104622c8c0618f3f104a433c4208857054a0e3c20850e9a9024b8c6538c35177643a45bc83c5290e3294a3693e310b222649ad86b71915521e3e38ca6a8db0da465a53e38152322a874cbbb136226d4a438b230186047c1eb8c8b070e50cc61a92e30f8e329426e946d01c6039404e807503d2167ca4490e90d861a9c9f1879b037a04f40f7948da19e522e42b8968a7c730d468e938307560a3c3e2937527c55226a1989b5136230d41d983ad04da0c741a682830f8a4d049f154878be610149b181fd21aa02c4a42c15923854f8ea2d93e2a9034b8ca40548386d2102aa40cab728ff0f1ca3ec41128f721643fe8395191551e607d812703ae171c64c547789c631e2a3ac2710d5d51ce26b9392a8e3234ca37c4cd0d754de69bc8552a8db1fd43fd90cf107e21740f7841308220cac1c782a4a8d738bc9c05469a81a0e52a33c213063d51963ad9226915b10142f988aca8c70b847d95461875a0a72a2fc7b1194d51761e38394a8b708cc5dd545980be019c0dc545788061bd491387870ee634741d993689dff49ac77f54559142155aa29c0a9021f135c085c43109490006087800102155146660944fa19a07caa26ccc1260a07caa25c2130645512642c8410a88f08449dc513ba6ce44ec9df544582c60802a20cd7b2881510e3bb813d06b14eee37a93baa88335dc878469f87fa1a7c0b08231054a02f40fc543f8b7a43aaa1ec1cb07fa05841ac877128771ed413683bea8730f541108755063d0cc60e390cf107e0cc442852a18bbe4a829bfd37f01c950de0fd925582be4952a1ac05f010950ce1108755064543e687c8824a863010405b542f82b24cda8e1c0cf23854ab60e092ad037550b62bd84f123ad50ae1f681f4a45303449145429839a0bb487653d1819a4f42a13c21f02460c8aa12cf2726da40aa79fc0c307da3cfaa11cf1726da3e92a10c2331f49507e41c8818a83b46dc00491b2a8371cc43f35419853a1c8c14a541787aa1b04110829ca82b01b48b054138be64382a08c11702520092a06c8150821502e0b08200a80b43442085403864633e429051b987ae46e29f9d0d103e94fb61f083e315a9437e9d881fc915b22b403490dea7cb098c1df53e386d240aa518c3b3074a0ee494249d5946205444ea53dd87660e9418f53d1818e00929e0c42d278130b64fe8c2d028a2bba9e6c2ef0e7d1f9e3f38d0aa7970c7c190804504552046408885ea777100c8a2826901a608041a982cea40b1dd490246af89261aba9dcc2ed00491e061ea90ed21fe0bbc3194331854a0cc40f7477f8f021dfa9bfc7ef10bd4de62d884c4a6d30b1c99682ca9e273fbc7cb824d1f553c467898f11049a3c7a98fc415263e079a942d0ff250a0efa9a9c3e307be2bba9a4c04125694b8e1f092e2a68f01a4900532d80d247e298fc03f016d4c5e1eb931183ce105401f91b2a61f205420952ed84663e8a971c3df17194b3606e8eeca5630bbc1df52a1818607d294fcaad072a3202947cd7f064949661df90ff04da18ca926c42d27c9488e9f59176a43323248c3866ea3fb0f541839146a3cb006c0bf51c79cee3e8c8ccc0632295460618383bea28b17cc20287c4a28304b40f4511b8de218ca3bfc77f0c65333e2e78ccea1e71ddc9134f3f8bba07d2720c3e303e9385e3fe83949c271e449134e0d8186050c0f74dff87fa0efa6fcc13d037537b6020929e9a130f5c6844dc782a217740f94db9824e14826d9c06f004936b61698fb29b5309741098323063e03ec17281a3067215743ad87ac9b4f1b341534d9b86ea104a6cbc6330ee208f41ab4d7f87660a726b5c30b05391dee14c829d04d20b823b8c7710ef618ca6b3c6db0dbe18ca289c2eb0a25357e1eb84149ab717a42654d5787aa0b4c1108269052d1b8605493aa8dbb1b74370863291ef0fbc98f410d8f5e23da018c03102190c5e240831683db11dc0f64d4d8d124b326a5c47523c9331e3ab8cc69a8f196c2204d3f87de4d4a619c5cf18651f5e2ea87d685271994149444f809e113a69ac3ff26d1349627c937e9a4713c49bc4d1d87ae4cb268cc3cb262d345601992b089df109c27742e984120ba2248c42509211fce21287f28fc310943f04d13879a337a660c5df198132f61f58cbc8e1b161c3864d118cf64bb2686c47723f9342e0198f3e9a13173c98848a78ca608b202cc059114d340e1fb890299ff0f4c0f242018be2080267cc0492541231603888c499eb01248e34ce787e2433c8658ce699db0fdc9d04ce78bbe33040f9875b027a1552671c5c109b217f266fc5c9277133662e486ab277133568a492430529333e20a81e7012244a2665c12b03d1331e175812d27a133061f887ba997b)))) (q (q (ReplayFast.packedGroup 6 0x4972747ce8f203a4cd47594e8f9d1e094c12c900eaa07171c1e395018202075aa7fc24d1f4953f602f8063058953ee37991f9058947060b291c0a9f3035c7544e8f9d1e093474d4da987aa087c6d454f787aa087c70954f58022008c09954f38d061bda7e9d3411fa551462ef83f105d60d5ca6c875b027a5142a78c0a703a953be2d594ed815e026aa75c06d24b953a68e1925ca9cf13dc3b787512799539635f94e38d5e18caa70c7912289513e1f885df289e4d9aa6fc5810aad537622f8ece8d1b0fc434654db8986155aa6cc2eb06a9535e2188e7aa9ab08cc74d54d38be253460fe806721a9533e1ea812901620782a66c081115600e40f04f29a19632f2772d1c303f1397672e8ee501ba3ca2a65c59f0b46133aa63ce5d298e3c9aa64ccc51ba2096c6ed4e519cba394406c8eaea98f096c79554c59ba236dc1278cc4a98745ec8db829aa98317a426254bf84b63ef29bcc5e926f152f6343806922c152ee4828cbca96f017ca5b8080a973017c04294b7801603528c1c36d02863dac73c91df230552d627e85baa96717741f88cbd02a2513a347c3ed0d1d52c6a588255049e3e32a58ce75049239caa57d4af04a2093c74154af9f5e096c73a54ad86160efaa55c84b102552a62c09490a90b17c40fe948521a9529e12b8f8ca91f0f5410f81290639518e119836d1d39517e175877706ad4f962c081bea19b138c46f42a780c205fa133c26718b60e14153433d909a0cf2709c03705290a9e709826718b643241338c5b054e2c8c16882d7177632941f6868f206b1f2c6534e13854e2c8c1338c5b220e384a346c269058a442405e86cd0d1a4efa709cc3507d22eec3e587d1194e30ce3478ca48f0300340bf42a784ce0a9c62d83d507ee1072153c3d50396099c62d83f70f020baca1d89b513620b4416b93a91776329464f8c33194e0fbc36985db28721dc469f835906ae24240b8823111f221041538d9f27c930ce13391208f03099c62d83f707aa1e0420e48e380c647e23c0cc3518b60fdc16882d728b644843c0914b26da01b40fc4781994a2eec65386d307ce0fdc7d2836d146e17c467690d5193e02f465e90d905591a3e36992a10d1b43349b3426788121a343c08c3317760f84204834d146e0dd4209885710ba433c41f883305c22eec51b8079194a26cc4d782f706f6516c706825d04be1a3c31e87d5115a1e443ce9037228a40d439886cd0e8e0a9c4718267117930ce204834d146e0dd4209885b101e215c86590cf0f0201e4709837b186a517c65e949d193e2c8c100813d034215746198c990ade31e2a2fc4090f020dec61a83df069a28dc1ba868d194a104c42d880f10ba1fec42b90cf00f226d44d88e1307aa517c6538403292650a4a478c8b09ba4dce9b980e68f0310241a68a3706ea1a342099463294e10244da89b11c260724a448c3507be216c407885d0ff6215c42590cf069a28dc1ba80790d1a3294a2f8ca70806524c876942905ca523ca198c8b09ba039405e833f027a0cec3ad914508061e02a47c0fb0252066c9e8948ea8c728dc1ba840928c5529e3db87d4a94b176c69f548f827a0cfa6d6c55d0f591a364da89b1069a28dc3468e1303920dd4a478a3700f20b4c61a8dad29462c8c73b81431ed2477c92954a385a644be134912e9aaf1b046ab548f86f65222897c401225d36a605882948d1b0d3451b837500f22eec1f08e1307aa104c42b885d10b6433c865884b1066203c3e38ca725422c8c34682eb198e0ff41bd8c991b52327c982c77d02ea0d626d4c5db0ac61eec98281a08d1b2eec51b945b186a097c65e868d193e31e4044948f1d3a36a43cd9490a943050c19d549f827a07f28a0c5cf2281523ea47825ea93b177c8bb549b8ebe1d8c932c8bd24c9526691893412246452c9b6949780da48d2a47c7a92922523c3968e9a986713c46194da9846636a2a4ad1390aa552469ba9123229601b42ab548f9d4211ec751548985d650e487887b3291151ee9508b229c27523c1b08e1307ca2adc1e3947b08150e76152839d066d523e1a68a3728ff0dd403c80891cf151f6a47817ea2cf51fc1b489fc942f01e403e8a169c27329ca488e13194e52443d8840328fa0bac87894410b5e1ddc8b382b706ad51f6a48834d224a4d4ca3e8857219e524e51b8b2312764dec64f5491869a521ca48836106f6104c17092e310ae433c3ea8bbb186a383445692eca923521c1a694909c1b28dc5dd8b231c1a30d2a48c2e11f660dd451b548f85da03b418e547d882610441e3947ca8ff0dac61a547d93920dac542545ba8b630d2a1ec3b306494f8e3c187c4a25f1b9c89750e98eb6330277fc3ab05da1a7e8e190d4869b0d341f289b1136a43a40e483d7023e50f45bc83c527c60e1c77f82eb1a3a0c743aa875104261a7c5dd83fb1b2e1ed431192848d3f099434f883504f13bfe61a834d21d250f45bc811f27c60e1c1f28369196a215c86790cb186a32f464f858128fa2c8c2ef8cc103e61d6c09e83350aae06f445080651dfd50f61c390e9023e50cc1eb81c9136a26c41a683e528fe0baca1e8d1d16461d44a448bbb2542030c41287fb1916078404e80e309ae31e2a44c2eb21e20fec3da8d96a8ff43a41a687b728fe1f52a40c58128f951fe1c3811f186a0f944b48857219e432c65e8c9f0b0251f459185df1982) (ReplayFast.packedGroup 6 0x99e133837b2191099e0f790c921e607bc86483fb05d6285c62d834d146e2c8c1f1826716f2460c42b83751969460e65385df18b60f8c867893b03e64f7c64f50c9942e316c1a68a3716460f8c1338b79078a07bc61a836b0816215c867949d2926329a50bc40922420f3c0f783f523060ddc86482eb1646329ca28944d0476204c8e38a1725620724a669508a563099c5bc9517156e0f349c181d30eae4c828e3d183079e0ddc1758b2304ce2de495894fb156d460e1c281ef07ea0f3c204841d05aa44848c18ca5238e329a8c1cc35164628dc50b9182a38f30d459194b3193e17a41338b790b02471c55b811f21d607042d08c8b00ea339c3fa949aa38f30d459194b3193e16042f487af07d2071c1338b7903de0f348e38813219e432c67393bf06664d9c2d880bd10a21b34131900eaa1332ec15753df827a4f7aa7dc11f25ea4d8aa5bc40f21a252728b3d167181a0db4505500fa01e0b3aa4dc4dd0152039aa4ac6530c9e0c8aa3dc5e9292951e60a38143163951ae36680bd0591089609482250645519e1379364a887083c10682c69ceb48a473a540389f205e29d6c49323691b1632c86c48f7f1d943df52ed85d61d543a88d968ecf1ed43b352b185d607bc1fa87cb194e513440991c68de71bb43798632a38b39448e251c7879a099c9c1947928053c0e0b8816b004939d616493ad04760092199c3eb0bbe330419981f29cbb1ecc9584e51807e01041914843a9f60b2a0f7c1ef06f6210a706ce831cea09347394da78b46125498f4d7da96e3c52421cd7d04ce210c16c8a1728b6471a6bec38503dd30ce7288e5d01ae036c78149afa8d6190a421c38703dd1ace27c85ba8d3f17c487a869e8c870f14208421381521adc2e288dc83df099c109864317761acc16f8b7918b609941a683e1078a104451b8857107e07bc2f984051086542461a48438eee517c3e282311b4d07be1338bbb16f21acc62d83c507c2104442b90cf069a084c5918e0d018607bc17583ff28851fbe411819f901e067a359c7cb0425190e3e38213977630cc10987d507ee4bb413285f121aa02f46538ca507de1b4c15588430fde0b94645450d8416084418f42e5815216e2109cc3305ca0f5c1338bbb16f2329c13283ef0fa2316c1a68a371a123264645826716f20f142088859111a22644d989af0152171413c82130c8630d417593a9063e0c7464f874101f61432321c3c50822216444c80a904fe1acc13c86430f5e1be41b58d7d1f66519c39687290f0e3f2c7e78fd509ae526a994c4cb0992124c994530587fa4c128dcc75723714bfe3ab85cf25fd4bd6a9692f5063930cea3d8bbb2a32329c6198b22a8f7099ca9793ed16f20f142088857219e51ec5dd552f8fa2316aa26c5df07e2433c865944caa5b0c7432e8320aa57186c7df55278eb6156aa92c495099d547616c8fb29dff17c477f551b87ae04a4191804103c1521e037817e9bff0bac6ff54679132519c1cf52ff825a54a20cdc823101e066a791c07901c935e697f80de906b0f94208481ba83e09fa172cab71e46099c0e2881b08120d341e38bbb07c22de4a8b8a3704ca20d441f948705be35e47d9885106d60b9461a951b07421f54a93951ca90f3c8c133951710362eec1f083c7290e099c5bc8265106a433c0e287af2542214459182e50be2546c1d090d5017a54946898c8a9037206c62d544b80ce05e241ac3cd102620d40e9944b04f1546e1e6831f0642084c07d951aaa4701e40d1503582360c8240dcbbb079e3c8c133881b05d60c7c190821301f62de4a8b83cd2a45206e5dd83cf1e464bb41328c3507ce206c3d79034903702941e681c5103603ec0e988131032214441c946785ca519c13c55298af2434aa91c2652a37546c0e9544b81f6512a94fc07903353c8e55b8f2304ce548c94f952905be2eec7d995271e2a2de40528eed238a00fc01b8f411cee064c51b55298f8e4a7aa93c0bd01862384591529f84ce2de45dd929f194e02941e695250eae4e0aa92c3ef04ca204c40c883f0ff620e415280df049609e294fcf230eae02f41338b791776030c59185f121aa0f741e6929f0ffa21642088c5aaa470d3462d551587ee4352791cf2308124482a3bc4e301cd3c8e55b8bbb0fa24bb413280a5194e32941f786d31e460aac41f94769e473c8c467c3f7119d3c8e7918bbb2a2a0fe43e68b2325da2adc13283ed018602946529477219e20fc70681ef054a04f411894d8aa2b2eec791951925da545455b80a5146e2c8c03c80c301bd54861f383ef186d547e2f890e0919f02f4467529f879a32c494f54778fea51dc071551da8be08c4152551ba83e09e2976c26716f13c8e13387d105ba3c8c1fb91049e47099c3e882dd2192099c3e88bbb1e460b749b692ed1869543e12b90329e47099c3e882dd2a1e2eec3cc8b2301863c9c79182571e5554661f683ef1649545e5bc80a5156d3a9639290b09d1b3a7474682571d4954563fa90cf28f751ec653550f84ce0f3c32e822b06360034004803b2a1e1074a89c7d105b952bea578fcf2846094c73c55118b66169428e52dd893e4b72a87c3f307ee542aa86d4af1cf23e941298fceaa1707040db8581030554261b58fb2aa0f1fec07355058be643d20ffc5dd03fd237626e83ef0da62372a80d0b701cd4cd62e39500a01f2284267415f82be)) (q (ReplayFast.packedGroup 6 0x7c62ec87f103e157de05c92ccabeb11140078632a1770bb485d55f39f7a3e8c1288fb28c5f188431752b985da4ae29e4c619279157c61f18410ab9f4524af84b958626573a531c5c30b822a9a522c5ff1176218445887fd115e433c05e95ef286a298c5228fbd1cee096c2094a638bb207d41c683e307da2e541ca8a62a38f471c7c855f18a3a0c6c28d55a19f1e56847de55ef8016002406a55ed89b630f2af5c4db18cd57a62f79145080a48940fe525987aa4962af3c15d037557962e185bf1561422e8458ec104a640eaaf1cc0f1b8e315aaf0d09f215211b476b55df89a62c1aaeecff91d02094c7d6531587aa4c52907d20f0989576e32b84408a7f12ac6bb853eabb30f1c1e28a5e9cb33964aec8ef301ae39faaecc0d901b63932ae2c0651dc700ec042481f903e07ca72ccf1b1dc6037472c4f159e3a3fb406c8ef48e9b3c543a68fb88503176414081f2a4f302a40528a48a3030f8c9f9503d807650d2812c30f2301405e3d882eb24f140462ea85fa812f025c1ea82d89d2f3d2c7fe87e71fb5291657a8a45014e5712748c1b9062606fa746ce9720223a4412682591d19404674b825b04a23a32748ce9104a6404274bce97202e092412a8e8ca02f40f41258ec29d2f409480b824f1d2d50f60918113238540a6814943d049a0964751543d9d2a094c80a5029a0523b741259048a51f0f540218047251d4b367dc92cd1ced3a6ea1e902b2066096c74d543da87a3acc1288ea8a87b094c1279052a34b469414c8297007e50f2aebc06700d25362aeac2491f1d574e2e08b10aba313c48da84ab0aa5573e8a483150a4157362e08c4aab973eb47e682511ff157262708c66a77343fc9dc83beab8f221c2fe55c589b64e5aae1c4db16d557062ec83e32b7f17f440f81f4ab7b0fb49e155bb87c2190c5664b9f89c2136c5cf55b989b602a49cb532787ce4c9aadbc5c10b7e32129c7c5d907c64e3aa6ac5b1099d3dfe03e94d49eb33dfc75881871eb156d644385fea6ff15c403d84e109093cc69bf84129e133cc476080d71e1154962a795252761479600991e4827300540048138a6431d3c99055b39a2620543214837a6b620dc69f55b187ca0f8c5924cdf815a1adc66f55af87da24eaad6c587024a0702ad5c2e72ad556a60b2823b06b5569e8e6930703c130b609081e893ab275461654a187d25282691c5cf1a4551e62e781e6a26b01b489a544bab3a512a4ead47913a956962e7851cab4702c408e81e0a8a30f7ca2855a184b239daacfceed1cee035c78a557580fa55d2153d383054d567600d801501a946a61248f968e771cec17a433b85ce0fa419d47bf87d61d943df91a9264d566e89282deab3307140e38a4cab2f02f49d250dda1ba32f2a4fc5f1293d436686c82a8ab2b1d5c991559382a246aaac8c16700be06fa86fc5ed21bd06de01b81b6ab1f04f43ad80bd0d9a4e44ab44ccb8b9e0f640588ccaab1b4494170558b87ee4a52ac4c0c312cd4a861f792a0955b03fc556542186ca5082ac3c5ed23d10ab61fd82ac8337066c0f95585842a3e3a777ceef239a3e42ac1c0bd2ad156060228294aaff17a46734b3f87860f1459f557da24a2c8aabdc17504015516aa28bfcaaf3115c03955778ede13dc2a855759d623acc2348eacaae71dbc3bc86beaae3173c8da415fa386057c012473989f203e41db85ba8d0b1a1439c556f88621422ab6c4d701cd5286411884d294155ae13283c9073d52861738367294155a62748d5aaacf002c00d8136aacb02c40f45533817a54caab1cc8b16f21adc65253b586e24c3c68c433985ce0f7c9df93b5067155861b193ea835b06b40fe545186c65142aafc6590d85557600e801701a9556e1ff85ef2aa21ba43e255598eea54e2aabc075037155563b58d18aaa71ddc3e25537aa6e0d6a424c3cb01fe212468c55518bde18cc3bf86ef0f89553e11886cd055155367818358aa971cf427c82f4a96f0fc4a5b52518b3e494227dc4fb0e7d55263328316aa8f006c00680b4a8d3006c05a513ba19e432c89d47bf8bb61efa0abc3c728d1054e0ab800302a5239647288ca860b0b9c1b18304955b040c556554586c630d2aa1c3710d563462a9bc0bd2a6d4cce1fb9332aa8300dc05a553f8c321bdaa9ec147235554ee1788358aa7315e48f4553784620aa2a84d50910ad54d63c19226aa63433c865826726ce02f4a985533827a1d6c3669102aa631b3416753e387fe4f8aa97c67b0c65507e1d090d499bf4d6ca0f8cde833f067c40b51ab87d61d948d58cbcaa3303f408287e8858b08ec1625517869e0b12279c74f09e554268678266a9ff00ec11642ada19e432ca2683b322750aa61568397055153e68678f3ea9371df40b4889d22be537a9b5c17126d5524e0b485e923d5514645293b508154f7e1e585c7020e075a9dfc3df081d44ee1f8913aa68b00e40984dc787d2371a953c7fd03ad43de02492a69093205c4248302867705442ee833b268a07ca182c40b21ee0c129c1c00d002a0202990c7530c654ac600e800f0169471ea7f8fce9e4f010401f831c8e9b036c73b47498e9a18443a44f019e0253e4793511b8dd6446a3c0d0c90f0202da099c0090265460e1908045063d43260098009016d32d62ef83f103e532be1f88cae942f00dc937426787e24efa0f7c1ef224a099a1a6c3d729f5) (q (ReplayFast.packedGroup 6 0x40c29a3c079262701f450d52bb8bfe164420952af8036003405b51a5893e3bca8d0cb950e95455e3ab852294b3082cb15474b87aa469204bc0970e2e1c3c479902481ab0f940864097812e455c06a872d0e421d2c68492ba8e97455c06a872d0e961c9c39083d514b2530c0348e9a8d5f19348a4852081ab025c3a587571a121abc06a4e5184b63f2a357ce51234103568ab80d505a64b3206ac7d1012e29643a587c71a12035438d872314c61abc8a98a45a97a3a6a357c0bd0aba56e452240d5a55e1ca43a580d500d2543206ac09722ae1d2c52c8d0914c64abc39480bd0f8e03542ae960e81ab45ec35795ef1a124684a0b80d5003e557405e9153297a1dc4a5752afa2ae025c52c8d092bde0f54a618013016a4b328d6c5ad0b6e13128abc74b2c421d2c8d691570e5258728e2c20d2c4546b63e882d922af1d2c04b87571a124712437c3cf10dd45062e18a9ca06b0ecc175936894b31d2c04b85f101a6033c3ab8a59206a189c926872727dd40d61ea9035063e0c8c108812f1dfd40d61ea80cf0192082c10f91c3288e40d252cc0971a12034c3a5914109a21cb43938a631a1202f48ab855d14b1455e8a994bd2be5450604b87d101a60b6468495f6a177136c748c4e1152937fe1eb914099ab02d410f93131e4d1d2e3e880970f4e1ea43a5872d172a56823a5c37b19aa025c3d387a90e4637fc169936d0f221d5c3a54dff85b20ad4aa64cd58f521e9c1bd80971d2234243978dff07aa2e548c2915726da506466a80cb255e02d26ffc7a70e5e1ea41bd809727924cb46ff44f589ea42ea748c0d306f61e9c748872d23593a461bd80d326da025c3d487a70f221d5c74887230e9713fc17b8b95205231dc7f88ff31cfe3fbc7fb8ff50c7e120414987310e954c5e7898e0d09c24c5a748d36d1bff2e548c248f180f60682317c47921250c360e58dfe812f02f43e3862f0fa223c4394872d05a658bc18693472c2606fc0e08067012e0c6c7485347817a4d1cb09c55d2b6e583eadc960ca68f02f4adb934728065832748c7ad297a5432186d62f0c5e23c4169872d0e520f542f880c9019e493418690e126da583c0648e911d190c36478962f0c5e0b4c39485f52c2623c439685f1249a0324b17862f05a61ca4a8694bd061a1eb2b17c62f11e20b4c1bd872d0e524db4aa6cc772c492826b1794031e2523c631788f1070e2824a5f838707aa1c6c3d281bf0382019c08f92bb2985282647883870c5e032450485f121c2034caa6560f8f36509ca23831f0642082cb074a098be20e1c39387990e361e949268e910c9923c650494bf14121be4393878d0f321c6c3d288f0ac27162c9d4954da6da54329f7d1612a190c368e7820b043e0c34a86936d07fa5532504c7d1017a1f1c1bd87910f3a1e9c3d493ef2c26134425a95b71411584e37c872f2bb656dc9a394031fee3fd47f98e7f1fde584c7ec53ef8f4e0dec9f752438df2490c39752db87aa0c1c1898d5f03c2169496d5631a8221052748c20b043e4954748562f9d023fe412c8f98a5770f54065826925760a5c02080b4ac5b0f1c0ec5361a6c2425c23090a2ac57083c14b5629a6c23b2cb0fc45f1da14d862368479211d18be3e8862f26c21ca41c3961ea6c318bc1c3961b26c147168e292ccac2f48943d6831b239d57ae2df899ea6c318bc1c396170e364d843cd95eaa6c30e1c0e0812326c2473ab13c6590d91585e31783872c2e1cbab12cfef1f56094c73f562388561a2446294e70c65245e2f49604922b082c8e748f19f7239dc7e08fc51f863eec7d98fbf08fa19b431f873103321a8447889171426245443f83690abe228c3b452439f76585492192ccac3315b4631462f8c5e5864b10c72d2c371c9ca5f56198c5e1f44b0c961b2c3f0b64b0ec2b52a19586e39791cf009a4b32b0cc7292c2f1e64af5d2cd2bbb39448d95347ab723fb2317d5b70fa21f1c1bd87a70f5218bc268872d096a28261b08fbb204a4d1c50453ef81a646b69b690259cee3ef41298fa28c5f1ea43d3879d0f220dec3e886f90c5e46b416c82b905620ad4aee93ef2c2e23a4af59024ac2f31dc78955eb9b3e366465d8d872a92368298bc07909b628428d6c72f279257ac06895f707ae4c5c8d6913123be46cc0f051ad8b42167c8d6855508b1585673b8fc11f8a3f0c7de8fb52c2719b418b55ebabde4d84ad0462f8f4e0dec3e885f101a60324067924d05b24db439795f70c5e0f5ca0881e1009a3a3a63bc4e12bd52826504841310be221c2fe85d70baa55d463b54e38d321a6c3cc871b279608441d994e2ac231ac401352b989f24ae2adcc4e109b62c04b088c6894b317fc45a87fb272e0394adc807d14b156e62ff88b50ff6039403e88b72b722a52b08c3f12785583e2f8924d287958367e58fef04b639faa5fcfb3297e39dab05d14908821f7432d8322ac133abc127902ea807136c2708c630ada28429a3c5e900d24d1ca4c85510aae034ca0156079e8239dc0f68fb4ac035804221534b8b7e314a1a0c3eb26960d02627c3e1178128265048a070ace313a504c56d0abe2822b02d605145a159c64a56058ada157c51956038ada3272947c049251d33661e68cd890cf175c433560187ae04a402181e0a96b0bb41db82ef296957fe1eb944706420c7c1059410abfb0f7c8bc55fba2920c8aafcc0a7147d) (ReplayFast.packedGroup 6 0x1e7437c84530e5a1c5439086db1f762284326870b9f7e3f147de8e771f863f047db8f8f0c6e1cc433686a10846481c101933e8db73a3c7dd864d99f25852229c7a706f6114c27dc6e70e2e43fa229c3870f4e1e441bd879d012e1324450845328065892229c2f720523fb47fc8e811ffa3ffc1898cf908fe1cc474b43259c1a036c78842ef86a6154208dc0970be20c941ea811b0e161c5437386df0db61c5c52c84fb05de1ea43cd878f0b0e15e43268453044244e426393cd085a18ca27dc11b0e2e0c9438587150e1e025c177875709f6454c32695f3248e44e4ae744fb8eae1c5c385831ba3422e5498a42ef812e046c38b86df0dce1c3ca578097064a046c38b83d50e16296436d86df0e2a1c3c2f8879d0f220bbc89c84c7251e4f3421695f70c650bbe215809702360e1c3c8837b0f3a0c9438b83d50e16296438785f1251e57dc6b382ef29ce13eca4381fa82370c941ea85f1012e17d49e0811b0f361e943d4850d06361c8c39684cb0992125439786c10af257ecb0446c1a51e162cafb962086370c941ea811b0f361ea428685f1012e4f042fa912f06361c8436084cb09921254b10872f08a6162a397c3d50a1a17c4a1394368637025c2f88325023644bc1ea879b0f5214343c787a527821934110831b0b0e15e422984cf0b6258249e6922529ca53ac3454453a68e57ec9b5832107560bb4b07431b812e17c4192811b0f361ea4326914904421e9439783d50a1a1e3c9e082750df217d418d84cf0b624f34a72866308a62854adc8eb29c9f3aec22f8ebc942b282412d847920952826830846120d11abe84184612109114e82694c708a63acc75b8eb51d5a4864149445384b641d4830907720d21904350844f28de21c218dc3d50a1a17c49e081cb095658842c5941f0ba252d492e81a90641046e37c8097064a17c422987290e5a0b4c26493470e461abc08d960b141257dc265849527823a34105828d043e5884b029255037a0c6c50a8e531cae09447508e4f01b2396a72bced91cae03647304e539d7e397c06c8e52942b285412d824f1e4a036c8224a15942a094c81f90412a9240e250ad08901b63cca504d08b14123b741288ea29413096c12790488d5f13249a385f1099616c408d93c10f3a1e441c3928f279a57dc35796052652082c50446afa0520a3478a4453812e0c942f893c107aa490cb0d845302361d5c8a987210c9a2964357821f024e04b486a925d075a0ff4a92829b23ca3352229d243064a025c2f8961b225e4f041ea960b2c3e1c8452c95f72c3a133c2d884952c463a6c93b87ad0ea25394331962b07aa2964aba94c7209a28547598eb71d6a3ae4756829300aa14ac8f68452942b066412a825b20f241a480e852b043e0c6c50a92550379413682990551d52415c825904d2c5f0a4c8f6844eac5741c4758825b20a1588ea7385510ef25392b0ec325012e17c4b0d9243225e5872b10d4e708aa5392afbc7552bed587e89784c92c3b4d1c74d561ba7820f5439386990d361e343cc871b099629642d89613a79a5392921c097064a1e74921811b172a1c843a59315825a4c52921c3870f4e1e441bd879d064a44bc04b85f124861c849479613099e16c42a893ef229601b40fd528fa51e110ab09c097064a44bc9a383d524861c8452c83870f4e1e742f893c127de539c22a94e52bef088433054e58c6609b4a7253efac0a4fba921c7a70f221e7492154d9a6c2467a9b5c2eb07fa4daca6c54318bae45d2a0bc3c722e9467e765961f1db90c9604b8325282e584c38a87170eae1ea48cf9247227250c409695f6a33f15e42f8919f00de07eab09d417064a17c404b87570af21e943d49613099e1324b04872d244a49740368e9aac27505c3d487a5064a15e43ab80970be22314afd960909961cb474d560fa90e07e2b04c5b10b4650c2afdd22500de4972adcceab08be3ab2a18d5fb0a45505e19285f1012e1d5ca0b870f0e2a56e48a995f3248e44e4a1855f38be257caadcd4170e2e1b7c373870f064a0dec1208b951d1d505e19287570be2025c08d872d0e4e505c8a995f3099e16c42d19431ab9e50c2a0bc7570be21e445ca8db3099e16c49e58551244a49740368e8e9b672e541bd88a11d1d230630c8458823717c49e08757099613242d885a3092a4f2c28d812f0236230492e86211b654f2e2d885a30a3d4896093811b11ae4972192c5f1012e4f2c390870b0996124c19287a92b710c9604b93cb0e1617c439084cb0926132438d83250d921d5432c87ad282e48940fc55b98f361b2432c9430a797025c2f895b9279557ce91281faab735454ad0d12505b15576ae3890aa97b20042fe5339a67222ba9e5d3cb064a586a93bc35324ee4dd2a0fcd1d075643529e5c325012e52f42f8941f27955536b04904ea97b1cbc36f924f295f4e7c74d53cb8d361e6438793cb27820bbca715431a1aa505e1d583a1063d4e7e9a0939f22c14d1e891899711890c962f880972a2a449416c8324a1ff4d048124325864a025c6a6c0b92b3d0c962f881cb012e0f5c3e8879d268e1c5c39682d92782132c26482010802168c2db84951a9a01bc16790ff28220ecc192943103d14d1e1c387a90f220dec3d3879d0be2025c89294170e2a4d049a3541787ae1be46d384cf2c022284b0a93eea68f4fbca0193471d5d4fbe758907104a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c429ffc3a90b4a0edc2d9875727fe147a9f8d3f11b314feea158cd108be33329f8c6910a2a362c2368cba91df1b1420e45158d2200ec7718515114e43dc4778e19279a02240318dbf036a09446f348ef8d22145487b803b114e3b8c03188ef08be3662477ce051b7a4f348fa88c784a2379228ac0891dc6017c2d680190d221ed42db87b3041614544638e190ca623bc31948c79dc61a440318dbf04a2379c0da93f08a2b3b8c03188c708d2117c9fd836104a20ea41db8dc51b7a06cc28a53fb87520edc9f881b50366379428ac51506414fc634885a50b664f34a0188e901164fc2463c8c71b323b8c02f86910b6e16b432993fa918f3b8c02f85ad0d2216dc4638d9911df19dc26748c79dc600643da87b3041618cc3298dda8d231a44ae294ae8d23519ca1b869122923812348d46708fe120434a869104b6094c8a48dfd1c02374c6f28dbd0d8a1e5c3d1915f114223147038e0f1c160a8415b83290a4e1cc470487690d42231c47754b18d8a374aa57d46722923332a33d46708f251d2a43cde904a2370a418c2050e620cd430b8831047151d6ae28cbaa8cf3664a1bc20b0ca650da2a1c8a10a8623128bfc02b22fd369e3da87b30856369aa2fc52b08994b8602292e0a8af117c68554378f6a1ecc215952e8e4b010414691b28d8b1c94362542f893e10e2362c7b5051e1b12a15c46d08f237eaa0fce3108da335aa01cdeb08d2379a9f7c7790aa14f369e6845f08d238029e6ce1508ea37ea9e0c1a523754ece70c8e0508c2336a9c6c63b0c72382a9b5c0631dc54d2632d90d2a68f0f4c0f0533f8a5619c43b440ef861603ba922c67724890b6e20d82daa6730c4c8e64f8d9c1a09641298f8ca647231425591b4a62f0ecca8b53158202067c99a42ab87c210441c782aaa5d31b4c08652db87c617648ba52b98bce0fdc0fe421d8c92087293bc52109e2149428d859f2655149603080390a49490e0c28088a04f0a349a44fa580724a5a7c8d4b11f223e941258e78a043409c8108501204548dea0690b4a44b157c4fc4ec5aaba4d5a756cebb0a023b12755ceab08ba3ab290cc5d90bfa45ac660520f84ee2cea8fcc5b10b46146a8f6c4e109b6319209cc13926dd4686a1a84ce887b175ca5e421d843a10f2099c0150265456691685f8a1bf0fdc86f512f87e60dfc20e50ff82860fa414050d38b9615dc86950e785ce54f2845d5090825415e17583792645413610a8f96a09301a48ac44fb89f6132281fc3ef10cd2826504847908da416a120c241229618649745035844e08a4004861923f140be1bd945ea03b1724a784a59878e2962799c115285d331e1eb8cc69e4b0f2c9d94f158196519a788c6ed28e93ae61dc80270d620e9c14d486d87e221b275bc5df27193ace02a9236900f10844034a078abe2c2a501ca07187e15b45014a078ae215ac5034b8787d62e1a286c3c70a193a862eb93390bf53a5e2f4920e9cc30f941f083df1721397e76584711db9396e18f851906392c861d0835894b30f345ac497d92fa31d42af8c6e92fb15942b58c948d831b044bf855f12f928562c084588e5f0e1ca2b46c18aca15ac4cc450d8d560762229c11325710c96757824b205d046e2eb85d90baa2c8204bc09708a61c5c396811b0bea132452c879b0f52494436083d71a12357ca8d850d06491b0604b84530e2e1cb408d85f50e46132452c879b0f5210ac394872f142a0f5428686c08e5f15e43974a598236114c38b80970e5a13242c088c50f521ca4a86474b818656f2192c117064a162a387c3e31275114e08d87a908a652fa385c0c32855114e3d2811a864b10ac6ad845721cd046e229832505a61c5c04b872d0992457c394811b2a190c9619287151cbd0c962298097064a046ca5f432587aa1c9c38d870f25062964215867b0d361e343cc96128237114c08d80970e2e1cb439484c905a6457c72c828d064a3c4a18dc5ad0b6e132a08dc0971cc2114c385809709921c8408d83870f3a1d2c18d83132292581c7dd470b812e39841c387a70856046c22983d5012e1e741bd88a10e9a1c843a58a5906360884b1093ee8237025c73087910f3a025c08d870f0992532c3908d5f1f760c4c385470f8e4e1c3c264411b88a6046c04b87c70df21f443d3879d06f61e444508e5b1cc31c543a64e5b9a12533c22181c90592101c96d9615205119362f4855288a7193422981c1023e396c05c872d012e567a72dce5b0e2e397e04b874c9cb7025c2648e5b0c9a114c0e09617037d396e04b87290e99395e2d494d49ca701bc22c4db3903e17f26d3c6890c6535365da855f1771245e629855f18ad24562af8b188c9b025c32687150e2e1d32326c0970c9a342448a872d1a99245632680971a122852326c453012e193439687210e4e35347dd83d71b4e245448b84ce922b0f5c6d3872f059a36cc957872f08aa2454a86842b22c22284a3a83fb206a4bb48c18e749b670f5c0f0842b122a50449b2826f22be5432326c0970c9a285605c8e588e5f2314a86464d88a6025c94184c908560f5c397864d0d121154b0295ca8e5f1e343cc93cd29c51b6e5838c7518fe52cc60c464da4a2079c2648da7219213ee6ad845888a70dec3d384fb08a61e9c3c8879d0c9a1cb43908b951b661c2c7dd464d88a60e1c3d3837b012e13244508b95262d114e3d3879106f6) (ReplayFast.packedGroup 6 0x392233fc6870d221af43c8802b088e19a42288875119a16cc22585ad0aba04f42a987b307621ec41db83550f0a19fc36d82511be6374414986c51be11b6e6dd8dbd0a02113a35ec687005615742d985a50a361af46ba82511b011af601d802b088e1af436d8d5300b606bc69387d910c51b6e01d92528d7b494c6ac46918d0e00ac2ae85b30b4a146c35e86910a0214146ac8d37118e06ac97046918d0e1af42d6844b005615742d985510b4a146c01d8515088e36b434892531ad91af6015855d0b6619a42d2851b088e114443988a30d7a140436d46bd9c1e36f43988335267d1a1e015938d0cd215742d985a50a36111c34386bd08a221cc45186db0a0214147078d370e624cfc194832f11c6379430c88ee8db714b42d6844b0aba16cc2a8844718d51af62d6844b005615742d985a50a364e3434385510076111c35e92531ada4bf46ac46bd805615742d985a50a364e3434385150f5919be9c6803b088e0ea41db82930df619bc35088cb099a1b6c0d28321045a089c30c8275051a090c35e8ceb093e345a36dc3b1076e0d6468782b523311a1e334802b088e1a1c1a986db08a235548c882431aca19bc68746db8b66112c2d6802b0aba0d4c2a9923f0cd2111c43a88cd0d2e1b6c4dd8d1b0a02244268dd4b11c0d26ee33486fb1376140470491911ba526ee2278d808db70d4c36d8d550df646446b249118a5a325236dcd550d8a358a227c191253500ae488802b1b02096c1288cbb26d635d213dc7191a0100ae0158da50f2e09ea21cd38d0cd247ba13dc02b0f2238e20d7c03b062606c402cd383026d00ae68d827b0056361c3d186f90ce214542238059258e06bc21c863b0db613fc97089bb19ca35444649187089d354637c8d3d888e1a5a227c671089d26ee31d86f90ce2141c34b88c9230e113c65946db887218ec28a86f900b206bc96387a30ce2111c2d285b30db623bc2918d3d19ca32cc93f8d0a8db7111c30c915d0db623964dd8ce48db718ec39888e50d2d10e628a86f900b206bc96387a31c7e336c3228731087221a447386db0e8934f603c8a128db713fc28392e11a8110e632284471a1647fc6a084ff25c101666cc84470ce218ec34b88c9230e01646a8402b84f61be43388515088e38c4700863b005635748f780588057380413d86f90a2a38c468d8d3d19ae00ac31d84470db6376421c86c50e32445c7198e3511960a4a36dc5b70b5a16942d982531b8a37648ae86c50c3238cc6f686da9a3736544888d1b04f6145431d86f90ce2111c34b88c9230e01646b0872d299135869638d509a3714547028de504b60944666936b1b7909ee13d87a91b2909ee68d827b07520ec43d88d611b3e38dc30687d5083a340471e8dbb04a6332271ec2511ae935866cf875b07620edc71b92c706b2360422392c704a235841978d509ac31d6c2d685b30896156c60a85331aa646446aa4d1b84f61d6c28a844b088e16b41d883b70b6638c471e87a91bde346c9638d610ab60d649194d1b9bde336c68d824f1b91231e4638dbc9c6f37ac1288dd91a02371269ec03b1c0218ec33884470b4a16cc045851b1c6e1a5c46588c9222e461ca2b80591a7a357418993c09a375324680c7b50f620adca794cd5a7fe3372477c04525a509ee488875b0d9a1454225827b0d16186433884470b5a16cc4778e010aa218ec66a8d011c661bec34b88cb1192445c8c380591aba01b41a4914d1a7a342c3ce8e369a031ed43614cd591de33543628dd899ab23bc3ad85150f5a23bc22389111c660a4c46491870cde346c46591171c0218ec13d86190f660ea42d283b725ce34f4a8880330eb210e424f8d0125ea0244146841519a923be48884470f6218343ea87a911de391463e4e4b9be2096c66e4e458df63672488c5151b3123be1d483b111dd09ee4888e450f36082c3d987b50c660044116827b0a2a111c1d483b71b324fc4932941b0642392c66e86c52991506e22393f105ee0c4c223941aa4cb111c9f887a924c9506e6ce86c51a62374ca0d8de0a7e31bec4c052658a2a01d4a6491638d8a3672725c1b3010d391628a86591c8a367437d8d989c8b111c63e49bb84a63732488c6710eb614542258423088e16b42d98e311c02154431d89110cb219747198e370df61a843988697119623244359187040a01646e287ad22ba3572488c63b088e1ed43d987b1041618cc48886c31c65244637d86a1122226ec4d2875d24c926ae6868865230e113a2acc4471c1238d47228e4b005619049038871222e156468a8e4925ce351236dc49f1355145628a86530896111c2db85ad04161c448b1872b27fa1e3431384cf09d24fc406984e927e2112c2d685b300f2286c2c4855128561ec436d542b8f6a1ecc1d883b70702365a9f8c7d305c1458e9f8916300ea1e9ca6253f18d32194c22387b50f66082c4c386328a2b4fc428a93ff8d8a331228ad3f10a2a33729f8c653089616dc2d68711207a133a28acccd0c8214546728ccd0ca61ed43d985a50b66082c9f88ce90cf21e4c319851b19ae14044cf53f199ca333422584470b5a16942d9875b0f4a146c66b855125fb1404348c52b18d51456666844725ce1e7c6598cd70f421e246648ce90a564bf2223d3f1285643dc47485150d224ffc2238d8b197611ac6ca542b8a2a1a44a01cd8b197611846c347118cee)) (q (ReplayFast.packedGroup 6 0x232c34b866b198601c447c8cc4810300ac22395c519b633343328cc5035e32b40408f66835f00ac36684d10e4a0c6a040d11711964832015c00300560af4040827b035e386213dc653286e3344388827b1c39020615e802b0102000c22387b50f6616942d9820b062237ec70c84210c82194c18b92d500aa34e42918e1f1a16141c4328439133e18ca21cc6630cee19e433e8e1d1c4236fc3508731040a22f218bc003062e4ff46ea43179bce19f41278dbe862350dc6cc82bd857a00ac0018d8b0966367a15ec02b04560af4a3a825b1b010af611582bd0cca020437d86a10c6e111c18b88cb1192445c4688d7b00aa0c442ac8ccd19ca00bc6858cad087232ca188c31122bd156602a9117010218dc22382531b7a37340178d0b19e234bc21cc28d267101563d9865d25ce015218bc0810c6e34f215ed5c504f700ec36685b70b5a4682115c0031b1506beae28cda8103458c6bd402b8056389c28a8dd6805700ac13a8dfd00063844a1b8e250c76111c21c80811bd2000c7089437035e3892040c0031c2250dc712802b04ea37f422380811b8601c41158e2911f2375a115c63b062d02060018e11045638ac0158dfd04f6088c04082bc887338a418bc6a10df60a4ca3788ca810350dc712825319a601940d88080857b09ec11194371c4a10ac22383bb0b6e0edc2d9820b1a76342c88b88cb052638a41298dd719a6130c14680650136494c940427ba86e389433582050c76108421584470f6a16dc3d983bd0b5a1694105868511de18cc7168d3b0d021cc468590c71c5108ae0018e11286e38943d9820b0cba4b9c6d3948700ab1e8c337402b888e00ac67e80551c4e37f424f8c66835f096c1288dd719a646446e140558f6a589a027c501190900ae6fe84470082473411582f70cba38ac01583131a761f9c39887911c5900ae0018e11286e3894020822b239a0ea41db8de92a5a096c6698dd7035e09ea001c04f0056000c22584470f6a16dc3d985ad0f62082c34380550ca619dc3198011256a0c5c21c86f7098e23cc15e80d31bba0ec43d88499132a1a3449b4439887212644bd44398e26377218bc7b527b1015601583170932126c02a8e3b009a341202ac0550d0e00ac18b849b0d210156343802b062e126424d85590df2111c28a8e3b1a0e37b4392865d1a4210e402a45598006112c2db85ad089e38ec683867f0d210c5e343802b00060c5c3628ddb089e38ec32084471a0237242ac87250d7a3412362c317088e319434383171af63404001844f089616dc2d687011b96094c66e903d098d0c5e34387171bb61a1c38b83170d23000c22585b70b5a131c4798cf31b6e01041299435198919fe020828d2366131a18bc6f90d0e00ac001844b088e16dc2d68691062e19fc71d8dc90c821af6901802e8cff00ac223867e8d2300ac37c84470a2a376c33fc6690c764432227c7b52abd00ae001844b0f6a113c70286530cfe00ac703467f889e38140018dfd08961ed42db85ad0f6219fc37c86fd1c12374c33b86f7057a131a33fc67f0d0f112c00191ac8cff1ac42278e050ca6000c6fe87b507761ecc1d4820b0cee18cc008822b0cfe33ec14d849d0e26263233fc44f1c0a194c6f68dd28ab3112c2db91b0889f000c6fe84470cd2113c68b805510ea23346e98515241a381a28ac7b50cb20a3c364444f8006112c81e8ccd04a636f447991ac80ab0154915431791e6131a13dc28d23a106be08f80b8809f000c6c7402f805e50ba015c6c30e1246b2001c02b0aba145422387b3000606bc7028cdb009e09ec32e92e72a2235043ac81ed032a140c18a81bd0fc637bc721824f06a6372213dc515035e3814015855d088e16942d9851b0ab238fa0d7c669000600ac22381af199a094c6de8dd304f61b147048e07052623248c3920708a2383c1a98d58835f06bc33485150056157400187b3089e0c5c32e92e70cdf0c54a888758862f00ac2ae84470b4a16cc28d83170d8a19ba18bc02b0aba16cc2d2851b088e0c5c337c5591bc10c5e015866900060c5c72389ab19b90c5e015855d0b66169428d8515000619a40d7844f062e23942238558862f00ac2ae85b30b4a146c223827b062e33942acc50118dd0c5e3348447062e58bc72443178cd2157418b86f90df634043c88558889f532466486c504a6392c6dd844f1bea0c5c37c86fb1a0237ca227c55d088e19749738ded2a2234cc2278cf6835f19a428a802b0aba000c223836104b60944a648ccd198633540d7865d25ce37b4a888cb3195a113e281849f18c506be66683610aba3394280844f196e0d4c3d640038a2a111c01d81af0cba4b9c045822b1b3219bc31d80031a6609446978d310d8a46441468d431a8a33bc149802f25b919be2238515005606bc0458d990cd2379468d82511b7a374c8c88e09052623248c384511ab20d4ca2f8e0e8007111c28a802b035e022c6cc866910c621948c380030f0e517c6fb4003888e1454015803b035e4b0c17b8d9910c621948c38869100a065c90e8003245506be28a8d99005615742d985a50a3600ec2238669271a19fc70581af08a235a4929867f0056111c334855d0b66169428d938d1c1606bc2288d69007637d41288dcd1bc20d4c36291911c8e44dc3378e48835f111c4388875222e233468a8d49035e37d41288dcd1bc21b148c88e470526) (q (ReplayFast.packedGroup 6 0x261c66984d709c626322e9c003052d131e4da8cad0c4e18b437b84b7098e1bf42ae86cd128226fc1f88ea0896f1bf425b85d30c0e189c30f842b0852261c4a190f5129e1a7435e494f803200442c480829287189c30f842b085235dc95193c48fcf10ac2148cb28d7b4fec9d945d38c4e18b437b9125136a134437e855d0d9a174c2ff43cd879a337a30ac5d70bb2250a2e9c8af219625049b389be898f10ac21685f101a6131a288c2d10d7913ee1e9841c885f007c4da402387c60f1c208401f8f9625e40d6801f09f610bc20285f30f8e008c00c891f11c207f40bf87770c2a26a48a2856709723fb227dc01f035a269421784fb0bea173c2c544fb803e10bc4d284050be606b43d885bd0aba13ec45881cb03fa1e6c3d48019004605fc2de842d0ffa174c2888933078e25640ec899305d602b419083d5129d174e3fe89330fce42d2217c7c7003e174c2f98615085e10ac3ba855b0f4a17d400891e309d233a2096c70f21a24ef200fc7cb003e04b44bc401f89a2007a096c12d0f8e26e2096c9410fb204b449947d98b860f1c96d412d928217d42ec87b1039233ac1e1895f025a1f644cf4ceb8f624b6c2de922089f713ec2ff41ad8dfa1f1c2fa81ad09d2007e2f7842b003210b400f918b098906b64708ce109721e943e386150bde10140d68ce999a6261a670c78f2289337627291ec99a710ac2148cd3270e117c66dc46d1d91335621584291fca3f642308e7e99a710ac214908d0c124282662c885116925ee201897a996f164420749a583962692659d3d31971256685a891f01fe257a096c12d12b122de2e188b6995b17044c94c6b8bf2444c7924c65828e4c52424c36d042a0b9c42449fb87da56224ddc3fd02c24b3a4d5c7570b0e36e24d2c7b12a092466090858712311b16215842f0b0217b43624995842a406a4c4c56f00fe068a468c4311e891abe46886af1d8525fe1888f4a92f71b941654959885210bc2e79156926f0dac7854919885210bcad248c7879e231a488c4052741239617583ff13f52346727846d08f241f2464c4611d05205640a81d6918f0bac1bb832086ab0bac1bb83f306a922f688985fe9153262408089188fcf267c080891e8fc70fbc75047d9936a25042df84e52b8217f496d80c311760f0c1e2895910c2257c4a790f112d225ba3d1c13d0eb6155a360c44712fe1b04808478587fe40ba3a3c4db0bf91c462eb93568e1345ac2fb444f8392173422746ff810a3a3237ec447130d1b8e18b8f728db717842a940878032004404346c987ee4baa362c1630aa51b0e1c1886e8d7b0fd48c746878972426a33bc59f0829111e0088019010a189c30f842b0852111c33b867f0d3a1cac3438677085610a435cd05f08c2419a353d22d0a151a1e214842b0cee19fc313861f0d3a19dc23b846b085210ac33f84470e56416a33fd36108d6120423b90908cef111c33b87270cfe1a1a348c5eb0b7519fe21584290cfe19be22e84691d99111e223866e843b00d410e4687885610a48cf46778cee10a421596291dba1a1630f86270d3919de30f862708561a1422e86768d0b10a421586270c3e3b1c76584690d3a3b322e9c5eb0ba519fe763867988ea3b4a33bc4750d3a3b4a337c42b085219bc7658ed108b63b5a337c42b085219bc2338473211d19be21584292126118484f465d8bb20fa46d9461589ca26e2302c5e32499111e223842b08521812304c47929b918163028ec708c63b22302c46f08ba3b3a223c477088d17961038209073d15363068d8d1b1e153228fc3e30a3d174e215842f1c051566053930a8a9b182430290f489f713ec2fd452387ca103a28fc375081d145624e8fde89f7175c2ea85d309a210ac21689ad098a1b8c27289a4889f1ec42f290f4888f10ac214847d08d6423221dc347247510e6031854c8697141c68582ff22390c6e1e98cce805f1904017408181023fe47f684651fcd0c5e18b8f6f0a5e3faa18bc52d0a563de2188c2bd1e8a14047a842bd8a0a140c7f0427b8a3a4d0c28f422b8b0e1482040c0811fde11a47f2408188f6118c7f440558ca222a2027c6a72a7e1b0a015c0350875000e8a4802b09a208ac027915f00e209ec11594371bb6082c115804f1b4e18d44508081286e000c03a802b088e1c046c3917f222e232ca64834b1bc6199c34b404f800608aca1b804f1bb6094c6ba404f809e08aca1b80030056036c06e8d1f0e4a3412027c003009e094c6de404f805602040018447093245fc88b88cb04a6096c6dd8055241a199c6e78797009d02061159437000600ac26885b70102145471d82531b96457c344807111f20ad427d4081845650dc001820b1bb6377412986591b4e36da001c02b09a2000c223820b0102194ca1b8dfb057a386c24c91ad0f6a1ecc33b897b0c650af638d844e8103000c6c58081057a0c446ce842b0f6a1ecc10586590a2a18cc3408dde86230c4470385151ba50c46223866500561bfc31d86971196445c7b38d9d009a145467942bd810238ec28a8dda81035714040427b91f206be15a831a809f37342d285b30a36013c6e24081810210ac01584470f6a1ecc1058cdb19c2333431b87010d021264319865d19ca06bc656827b241a232c8ce86b90c2a331414691cd05ee1d1a13dccdb0cd6199c6618ce900e223e490094c8835f1c0431b8f67222e) (ReplayFast.packedGroup 6 0x495a40fc5d9103e17e2008c01121ad0c6e008831a997f004486f4cb3802257d2656c0112c6130be00895fe967b004492c4a3180225392504c011288d26fe008943c93730044ad649b580224ee24d6c011282126a60089320934b0044781415f8022057a4d0c01124a9267e008955093370044ab949998022556a4c5c01129d1261e0088e7492df004497646f380221bca4b2c0112235257e008932892b700446b3495380223b924a0c011290924ce0088efe924f0044914491f8022470a48dc01127a124660089284921f0044518480b802252223bfc0110efd1fce0088cce8fcf004461746bf80221afa3b8c0111b2d1b7600886dc8dfb00443b8465180224ec2092c011024918fe00891288c7b00448cd4633802218ca012c011004912de02292aa835f145c0d4928880ab01540d7858504ae3602046c363277d01560d78d990f3201542c2863f1b0101560d78d991af61ca404687a50f321e3431e84b727d200f402a800307760ea41d892d9286a0a749fa44b79b3235ec394808d0f1a06bc3d287990c7a12dc2d985a50a36000c1db83a9063e2fd225bc4b70ca21bf42808df50492373237ecdeb04923712328cde5049236f231ec003076e0ea418f83bb0b6e16b41d885a50b6619f450b88e31b121a7414e83590ca2149428d863d22561b147038d070dfa38cc2808e468dfb2cf453b80ad17d11b165f78b430d6e3002046cd991af61ca40d78003075216941db85b30d8a332465f87a519ae1e6418f8ce505fa1bf433e869d0ca2146c0468ccc8dfb000c65f8cc90492330a362c1af000635c412a8d808d830daca5b463f85fa368231ec0030c7a36ac6da82ff1a5918f68c682fd060234ca30ac67d11c515d69b781ba835f1b046bd8585049a106c3d881af0e5a1f542fa87910f52161431e87a70c2a35d46ca82591976018c21c80891a56061492f85751b0d18562d685b30d8a371431f941f0c2a3852362c5ad0b6611a423a84810d8a18fc30a8cd08c7f018c04481ab24be18fc9e646c59b7e36f49308cc28c7b1e7431e41af8d8206bc0018d75049a35c2360c7a71b311af6ab588588c7b000c31e86391b6906be0d78d7b0e2e34020d7cd7b235a06bc8af4615a22a185231fc5ad0b6648fc30ac555118916160018d708a9b0e8420a444f87c60f1c2e1940d03b1111e1b8812c885f13c42bb851a83ab04040ea442b89ca45d2162c01107f609a417590f12852073c75c8f27004a575c162442988aa48d220fc21504f9080e7b58e79030e3d0a0d6cebd1d86119475f40eb801a202a043c36f0825004604389b5089e06b400840a386f24b02008c011130d00d62998fe6803f080c324803526b100661e193548023004404386bd0fa9004604389b509c2004400f89408023021c4da8965137e111c2ae85ff115e432c86783e5003e18540e381f50c024a8405f80110b7e028a008c13d12ca021c4da89bf0e221d6c22784470b0e160421580190022266449389530a660e04960808512b601f41b78ebc814701444df8087136a259400f844f088e16041f2855d0bfe22bc865891b0e2219b4458888d11061be43d78615083e10a4487898b086210bc43d84a1094603ac35080a30dae23543ef442f8cda166c351850b0a121b5c074873111a621ac3ed863f005a1292214c9bf010e26d44b2801f089e111c2c083e50aba17fc45790cb12361c4433688b510f21be43d78615085610a4276853325161a8c36b88d30fe610c484684850f4a1cb4504401f889e007c21789b50b0a1bf2217c9650a9a266c00f85f5085e113c21489bf0b2226ac1b7895e8a9b24cc2a6801e8c0b1344ae3401f889e021c4da801f0d8a1f9caf586c1115e26a44df90cb197a547c4b7454d9232113e48f89b50dfa153448f89b5089e181248fc91f1337157437e497989ca4aea48fc6bd123e25e2495c09709d1247e495891f1b36217c4438cad195516462e18cab0b22148a4c9c4e50bfd263692d88b093030f0c4c047a3a19e432c30087a326ad26061b8840e92cb1af44bc46c18bf61574360460589a21812291c3c70a4525661f8893b0ace4e624a8c2d105290dde1f98376929f175c69f494387de4ba249ec3f505a24422497c5d70e8d24ae00f89be86ef0ddc96746bd8fa2021c27486bc91fb0fc449d461f91fa187c124950e924f26844cc8cbd12c91f9e2eb85d513591af64c38087136a138435e460387ea0b5420e45d387a64a3225bc0031b6236bc2808db4885b0eec2e94087889e1bf4215842d010e181c948449b88ca11fc76340878dfa126c30184b7010e261c215842928061f9c87a449b889e1812192c3251f2d113e24d89b50f9e113a48dd3670f7a176c49e461fa056093482944b78b121bf224dccad123612dc30f85d70935246e3e8844e8937126c2fe48d186fa441a24dc44f0d9a22bc865849a915322f479246bd803200440428cd48d0b0f44999461f89c2261a25bc44f0f8e26fa24dc7bd07ca0fbc3738950889f12dc227842e8933126c24c8ef8889f187c25b844f0d0a24bc49584d5124d1a1637e84b70c3e1a142c4844f085610a44c384d50b0622a4a7a8f4508b63d1a342c98d1302160c2c4891b089e10a44cd94f502022342316c3e30c85187e37e854d0c3d189e1f084108c3f26d400f84b6898f3f648d28ff0896f12dc37e84c70d0a006400885890106)))) (q (q (ReplayFast.packedGroup 6 0x19f418b91fb06165052332c2930a4e15ce91e90e51ffe149418b4293852619940248fe323f63de44778869227a1eac3d08fff201a11dc0c785010ae523be0248fe30f561e847ff8d0d2019199621c8e8a85270a4c33280db05263a2c7ea867d04aa19ae7d093fd1f890c2e1858fd48ccb0a4c7458fd520920c2e6d18da504aa3e847e28045256a229c159830b21d90a4e01c926e809301247458c730526401a024c0490526401c3358fa125aa3f546d1824f1f6212dc0348dd71f89141647c8fc4852701241498fd5082e3e8412c824d1d1610e47d844178cbe23ba024c417200e01247ea829384b609447458def1f6101c633480711fd501261498fc51b4614147d886651d1637747d080490cbe37246f680691dfa035c7904ddd8a0a3ec414986651d1619ae20b8259200d199601e81b5226d14161498417200e094c8fa8e8a8527105c8038da305263a2c2828feb0cca3e846ee82531f61199620b90070526096474540718cd619947d8900b00e223e2282c2931d16105c803850504b63f52282c417200e19a47a98fff05263a2c2408fc51b4609647d0804925be4034282929d04a63de47d8806d1b910a4e7ff8df11f4249847f58417200e37d47e282571faa37dc43a88cd049a3ec48c8900b05264fa48044df7882e401c334803d08a2494c7bc4df5807a105c8038469252e3faa6f8cfff082e401c6f884691be937c67ff8df11beb57147f54df1882e401c334865f1f8a37b477e803d1ea650d49b580851e423ec403082051d663de26f7c03d24dd37361278fb0882f105c6398e8a882f105c79092d91b99375e79090271b9b035c77e44179b9a002402f80691d163ec46f884171f4137366d18df51f42375c7d880491bde3a2c20bcfc5256a229c8138efd1b46093c7ea80dd1b9a105c7fb4df59be23ec46f9d20b1f891e7e3cf8fd49be337bc1258e8a9bdf017c92f4deb8f563f526f4c4770f3f1eac7ff43138f3e4032045c669049a09447d08fd5007650240459253201240347bc850108a24a6c438818b222e3d4c01783131dfa0a3494c4de785a643f26f2c00d001205fa0aac0e9065e06240aa4de39e4a444c67e4de1878e45e26efc77d292536be1e3885710b2433c3fe86010316075a19cc3c306710c161e18304930f0fec4c3496f86f625ba2d5c5ab1b5d33263d98cc8888f0f0c2234ddd80064aa20eac5c703a912de00184b68cdf11ac337460988e218226edc3ab262d37661b390e69ba323cc6e84dd780064b5a6b0c3811ac1330e2bb8cc2985f17b4617401b801a006a217c5cb085d23961bd88e4921f0eb44874dd580064ada216c65329fd0f9e1d4842c86630f9c198469f83961a7a3b8c3fb0ee10ce61b18338860b0f7c1824987a886261a3c0d1e50f0125be1fd896e92bf17a44af49af87c226ba6e9d5db251d32b61eb8cac9ba31a0c9cf4a3192b628c21dac3b52969373e1e19450933f0ffc4cf4dcd800647f26e5c0a928e5202e1bd880a9b93000c9654dc59a1258026e1c3872b2924ce1088932921f0eec4874dbf8e5e33e44d54cb7996e17ea6dec403077d36ee22c84c89b730b9cac94db7841a082c3d391849b6b0f8cab08dc69b6743ec7d840b3878e0f8c2ec87d9082203649f9401d8416003c00e80b31dd208347758017049602147264db1878e48da6d7c5b1097615426d6c3e5286136ae3fe88b119c525261e58394924725244914da781524e026d0c57f264a058c9d184b50aad367e27292e89b3b0f0c6904d9999ee365e06190f89b2b0e04a4d4d8f878e17240eb4d8b8abe0a026c4c20d041635943d38f909b0f15944fc40bb8eea16040b180bb1b03536c8a24949814a029c4a44d7b8bb245da6b8c26728d64d9a6b6c56d199933a61f0917899cb35b46748ce51ef933a619a8ce9205535b682c8ce91f0135a6b0883be9acf1f3c314c6290c42083400780170416021434e8d659f1a38347d7824b1f35358e6fc8cb498cb172c278940f2a5124a62b18c649247248c05489289ac305a444e439f873e4f6a6aec3cb2a8535662a885530eb604f49a64d558bd655626a4cd491f65354e8c084129aa339a40c88e809a93083410595d51f450cee1b1833a9a8b02a40538a609a87019c03792469a8335047378f8303263cf26a0cd411cce06347b04d418312061c75f4d3d914224f269dc0e5272a17f269cc66f1d8d34de1659443123502d60098009016934ce9f581f29a6326ac8a4872e98d715c46354d2f85d60de4190450d8b92029c286459b8b9204040ea84311032205c442888f0946166c2854d2d87c650143854d2b8aca349e27085fe9a43170426d92da9a3f05142b382809a3710c42b78fda9a2f10043f74d1588621212687d39501c9341e2b385fa99f70f4c2e6930119f61052682c5f11a074354a6887f29a0317546664c2f89f205b42aa401b803600546174cfd8ace27e267dd2b919ae340a67bc5d90e1533ce13480af01964d92678c387037520460d18811081d33be867860099d7027486047ef8bce240c00881fc8ddf1fbc0f946e98dde1ba43194ce9865e0cac81b4ce59f020cb47bd4cdf8efa05a4a6f4cd7812200fc0084cd5a1aa0e840f34cd38c460dec17586250c321dc2668d30f271500ae32485030055036e7fb8f2101b63a2a667c0df216e0762666c5bf0bf533261db83a900060c743ac4cc38bc2) (q (ReplayFast.packedGroup 6 0xd1417987ad0d3618ca078c579017203c2024ccf9008a148200ec579002e449406580d1011612d415a82d3004217a400e91e90ede18cc0e1865f0a4201140249306838715e48f482b503861e3415a8125011235920e1c78d0af2148421f80da803b018c2bc854f003a148405c8cf901e303c439487ac81e30a7c6b2869b0e3e18cca7380f11f2e3ba406e8e7281e303c41258eeb01ba3eaa078ce7f1c9a3a14744849d241d022e06880cb002e0ad42bc9125004213c42f495770aa24cac3be801d011626a431985210f1a10fc32f80db810a3592045c6e71d4a3c4200ec1252261005e37380210bd2005c00e84f10af20b2404588a100664caa045c2c90af21df41fd91e9059645746ed83a507720eec06d402189e215e42f4845527dd007606880cb002e007409285790bd203c43be8021038615e40458125038200ec01e81bb0a9e187c3c4927683871e2c3ca852124be4092078c0d10196005c00e81250af213c42f491e90aa23494a498033004a03c40d581b38f4e4092078c1c12b8a00f429087992309036e13884f3123226a434d87ac803b015407882bf0bd215e400e877d23d20d3c1a484f10aa212d422a83fb01a2032c00b80db0fa2070c92781b31ad1070e279869b0c661c6c78841b3a49e1eb48a986550e9e28c41ed40f18af213c400e877d011217a42a88455002e0fec37382c7076609c44d4873f121e1a6c812401d8bd2008400b857909e2007425a80892aee4fbc812871d0d363c44319401d81e21f4400e40f181a2449427885790bd245240d991e901e2154a0d9d1df226214843ab92c281e3115400b85790ede153c0788521008a249c27a88a7265e493a078c7530eae28c497840db89e215e42f481c90b9e018c31f91b509821474249855127de1cd200ed1250bd200840448579003a477c8f491850f2a3e4200ec5e9003a0086278857911424fbc996401d802e249c06580890af2007400891851f221e846388520803b13d41c58f90802f449437384f10af217a40108017001e0834a21898705920e841d783b1003a0214078817923d2154c25e85470b9e036a078c621001e005c04284451a46036e95892cc803b083c10584f10bd212bc2dd85cf25620a54491801c81170494af3802480e3324c1ca8abe80c7173c31f9528809313d4493403391420bba018c69500fa122a017c351069e0efa014c20b004a09bc31e92bd22c100060248fe30002401c014845f08f211d47f58e8b1ffe3f1401895c51b6500ae33b81fc805301247f18001200e18ec6d18da500523a2c12d825304b23f147ea8fb11f4200ac019900900c61a5c4659117005e3bf4020828d21923722031cda51b4600048038fc504b63f541298fb104b23e8401990090df6402c28282b72682002416d8343068e4b248a340338cb20a3ca008229001600241878307048a0abc31182730876452a015c00100e2401a014c001200e018c7d082571faa00ac0148fb10002401c0318fa104ae3f5421c8f5300663fac33480491fc6218c432918708a20a7c7bc406380524dac7d840339f8a00a47d888c50a4e1a24a368063041a01247f18001200e18ec50b82431142457c79083291e2a00c47ff80331ea6022c01d8fa104ae3f5488a8f7900a2201a045c063041a44dc0128169009b0bc49b840338072149401280f10aa900c650b915f1e2a0acc45088c500c6083400090070a8a47d47ea854305e2009401d82571f4100ae8fa8ffe805300a47d08001200e09447ea8fc500923f8cae291f51fd6022c7ff402980020934803400180023a2c0158f53005206c40444029806600a47d0402b80623ec40198fa1005609247ea402b809a00cc7d080491fc61eac7ff802b10d2239c28187a1201a0c043a4403381b63ffc3d580011d16036c7ff92c71ef206cc7a980e900923f8c019804d1faa06241a583128367000474580db1ffe06cc04440db8aba00c47d880011d16036c7f58675085a0bdc02680491fc6070c0308f79062e155c22888711006487c7a992d51faa0d6c1958c14838700047718e8a81b710b497d86530416439433d869d29ce28c2026c0011d1601247f187a51ffe11747f5804d2b8a3e82026c0011d1601247f187a51ffe11747f5846f1fee49c477e867b0e3a402424f82771f8a4a8c94b864f007240341888f5306020872014cfd5006209247d8400180923f8c1498fd51bd23f140188fb105263f5400092d504963e82000c0311f620c2c0248fe3000240243208f53005221948c3824b1f42409c77e80d71e42037406d8ff680030c2c2ae82931faa00c47d880491fc6092c7d08fc525aa013438f81c3051e3d4c77e82f7062a140c0ca900d0a42342c4348805000202944ed838305c50c2e3cf82938062373206dc4b50f863faa018c2931d1615cc7d084b70ae63e8418582931d16036c7a991fb11de1eac3d08f7910d23ffc80680e9100a00c22b9cfc505263a2c9058dd6896f09547ea430b85263a2c06d8f530326061c7ea91fb1ef10a4e06d8f530cfa368c6ea88e31f42285c77e8df31e420a4c06c8ff6852701247f1871d2012127c13b8fc500923f8c04492a30702193c7ea900d05f6141c10e40db8526149c06d85731d15036e1858da300ea19947d084b700d2036a332c2550f4e3f52185c6651d1619f41858fff0cd609546f5430b8cca3a2c1498527118a) (ReplayFast.packedGroup 6 0x1e2a3e1c13d126a25843d0c3fd25291e7e1b88979136e108421187c7137a0f944c0885d10f21e7a1ccc3c306e20d562138425196e0e641cd928a80d30f4c0a2813d00d210542e78771127101a609e814500d20f4c095803f1272079c1fb827680d304f40a2814700d22c0c49f4069827a01a418d958b127101a609e801500d601a43d0813706aa258a3d0c42108463f5c28b8fe68a6b1a2421184270baa14d444b887908421e7e9bf89848f1734244ae42af855e484a3c4c3d307ee14523bfc3d307ee12da344c4a11365162e25089b30d121dfc27f85270b151dfe2df85db0f5e109c212928a8b1712842c58d908ee30fdc13b8ba08ea70274251888324811a2634484a1084e108c4d989bd127e175466688af112214d409e91f28d1312842138425038e17740a2868911361fac41481f3073621f42df89b289431f4c25089768e9f173499d474980f6204239fc8e1098657a2065c0cb11e11cd62978cc08e4701542dd4705880a0c4a250c4a1132113ce1ec90c1015e105405884f28dff15340fe44418886110400488c0894312843e789b68dd34b1428544a18dd21c1425085cd0bc637144ae83c30dfe4e1430789a70b12111c48e46ff89421bfc1f1898509aa1c1439185cd0392178c02a85df0f5e071c21384250c1a12d4259868f0822255c42b90cf219621ec65a8cc10b8a04f43ad899d2ba24c8c4d39103296625b2391c5e307c6108c7f28dc50c1a25747f383c30822215c86790cb1d6e32d466085b10a5e339c4d347058842108c7eb87050842261403e8e7a8e0b1be421080650e0a0a7c30d894d0d6e3f7a382c083006e00e447f46ff8f9226f237ec11102bd12862ac8931127e1bf425085c5133a261426a85cd08461bfc4a683d9218202bc8968ccb082a469c157891d0696018403d806f1cf91bfe21086b70152129237ec93f0ab224c44408889219620f437e894d0d6e44946d389568dfb17341ec90c1015e105405884f30996255c1ee8405137a1b4ca5287b9134e1d6c2be82b1185e0d2a250c98509aa108421284a109461adc04e90c112991bce3d78427084a176c4298cbc8dd326442ac89308dbb051c6e746bf8e8214222acc4dd0ab11aa617593048d3f0bac1bc8d348ab31084212945d0b92156234ec21504b91a262138423028a14d233bc5ed2655068e03c8373034519d6175837b2a5a0acc967439f87ca1ebc13283c5073d19ae13483a305e20a5c6f3804180820092334d5c9191519960538d970e15197e3188659a2262522328c0210b9e07243284655804217a42e781c90af213c42a8865188ae01548da8493092a018a327c861216518fe212842710890a4638288db26cd082e7e6832f1ee5077e0ef820a80b7016c22e91f723e20a4231dc5e707b607f2319c5d70bb22c6a318c5c1125d18a61e28dac8c4707bc5f046218c423b0412590228c4309241278e94826300940988137015e51e22c2c3d903cd15ce13482ce8a8f0eac880454389ca4e6a28dc51b0a86271c0838a128a8703fc0818a968a3729cc4f6810117b9036e32a86a904e1018e06d80628a2b036c682450581b6335a27ac0db0dd113ce06d8d168997036c3f744bd81b6334a25bc0db1a05127606d8cfa858b036c162401181b6004218dc0db0635126606d8cbe8917036c656445181b628c221fc0db137d10ee06d89b88873036c4d6442d81b626a21edc0db1349057e06d815e8777036c4d043b981b6267a1a8c0db13350d3e06d89988697036c4c5434781b625ba1a2c0db0de50d0e06d89648657036c4ad431581b6254a189c0db12810c3e06d869e8617036c493430981b6247a183c0db12350c0606d880a85df036c3bf42db81b61fca163c0db0d7d0afe06d87708573036c36e42b381b61bf2158c0db0ca1049606d8124855f036c31f429f81b61f9a138c0db0c65009601280db84e2036c6db429383c2078c1d082778b3e07f2139c37519b109c606d8d48848b062c0ca8e6a84870f0c6d6421d8eea4512108c3ef21b5083e8bb90d1216508361e18db48417126477841df898e126428a41c38e523592097c3ef1b3d036e6b3862901b626c2078c3d5202d036e3968729041a082c78984e11305032e407885b0825007609e9526802f433c8658cb5269e3302007c02109e215e42f486e7002e0074065872b0d361c7c26584c924a23c4400789a923f24bdc9e5400f841618c4007820d19664a5c7c887a10a35032e2f48579025e005c06d91e9053e1b9c00e80cb004203c2031c9a900c503c616986e70e5a132c2498d89135203c46b2412f8f22036a078c049172a089a06dc6e7002e007416980db019615e4278872d0f0e132492895290a36115c67c80470dfd036e065857909e217a42a891530f5a115c396874f0ea64bc44af800f0dfd032e01084f10af217a4106808b00660d4c8ae834f0f5a13cc396875312bd022e278857923d222fc2a9401d802e0b4c16a82b501a20ac415c801d0116003c0428d751976092c2c2408b8af218840078211041613c4045808501960efc2228f910f42148428d81df06120f6a065cd6f1ae6092c65c408b801e082c06d401d802e008400e808b1351007600b801d01171c8c788401d81960344031808b096a005c15c82b1056a0b4c16a8579004213c42f4801d0efa47a40b78025009203c4023812f0a360f6c2d285a7077e))) (q (ReplayFast.packedGroup 6 0x26d244bc4a11911200e401887d8f8e328a401c3c70b86200c6d647c3993e1f2c3e14871a9564c9a3e1c3c119461f4465087c3100f44945dc47c389ca0fbc97485c30b7e17c455a877f19290f061e08c9e8e1b0dac91143c18e1a201c5198b1f18ae17641e0820f21e630c234ecd2119110f0658f870d100e328c3ea8c570bb228cc34e8b7505a621c41e083c707861f0c55a8bfb115e072486783e7171630c2438c26907c61b0461883fb22764bca34ecc5707c6176451983c50d82190c618885710b2217442f90cf21961ff44198887196a099c3889367274e35b409e80bd0eb61b3455a8c95220634241188bfb00f20dd434e4807963e315c5dc85d919ee433c4578d2d0f870f1c1e18ab517f6342464496052b6e201a059c0b3089d1c3664f87cb14661f0c3e883f510e20b443868ca290e32c7c3e885d919422dd427288710ff622d46718c8890e31b84644486f956a32842a18b748f871f443e1481d9066097a401c4e118e91f0e5198b1f177232842ec84e501860fb403c89668e1b09a45198b1f194244ec27288af0bfe1bce2b88c748d134db48a5806d160519de1fa83d3071243ac08f936329f6167c2d192af2192542c1d991e1201d19ae86590e88c7717349808415007e0ff431d8091120518fe163866a84ef533c8759363023e168405783bb04ee0eac07c815e8ab352848bb4483801a13f2213c387286510961f290c51a7d108e1f0917488430fc43d781c7219e432c19988508093089c978804887cf09a41fd90f10d1a39741f3823d058d0e764578ce287370b441c2886e872704f41bb438d909620fc1ef8233073902ee379914480d30e344de839b01760e4c3ba914500d218fc4bb83c70dea189c4ab4393932218fc3448069072617544b987c70ab2268a1c9c0690d12170c0e28427084a108443d83930846385c458442380d21a242e18746884301a434485c3115e1d1a05dc0bb123a1a2442e88790842108c4388991130a13642b88695090502ee42f88870cee02ea379c4c3067d02ee1cd840500d21a244ce92250176269a33bc39b0cee217c44380690d12269c6c3898487370e6c49f463f8f961bca1cdc63f07360e4c37986890bb201a42e187c3085621c231fc99100d2071434485c30bb218fc45887468de70e344de46e98aba1a9a1c6c069038a109421386890b86175c3d7838d10064a2a1c6c8970dd20e241c6887d103a01a434485c303ae03ec379870d127d1bce374889700d21a242e18427084a1ebc0e285d72516157467681bb134e0584379896c8e1b21f440e80690d12170c0eb80fb0dd2175c2138425275e1ebc0e2928b0aba20846b1438d912e1ba41c480690d12170c21384250f5e07142eb928b0aba4ebc482838d07820f2c3dd895d0eb61c344d5875722a6415c4b687d10de6344492b89a68dd3247434480690b86109c21287af038a175c374928a91371d6c35348978d12175c03485c3084e10949d788b10bfa225c3448069084e10949d78859078e20d244bc4e112e122063ab88c690fb01a434485c3038a109c21287af0bae1672438c7c7136d1dbe3bc876f04e121a6278957e90cb0f1c0a885dd1a6519de0b18d5489430f840ab42db89f20092034c4a100d226ca04ac1db0256025428282db00d619da429c6e70fa920a66c0833e80d301a449848118c86162c42b46a7a722356a034c6a7100601a2405c4570c99200e4ce856b13091a9e03486a7123a1ba62b889848d4f4df44c28565134e348c29ad42d0cb6482224cc1e507424e821ccc6550ca2477432643558e7e1542155c0910372516401b8024812b17b427885cf039207ec86a8cd505620ec404a406980d2269c498835505561a242eb87af073224fc4c882ab0d121ebc2e08802873310842f684990efe03ec4ce86e90fba360a1aac6a705561a242eb87af12ee24744c885c10a6a0e641aa893f12ba0d841b586a912d91a9e35382ab0d1224c403489a7101604740888811127e058c1a548119016048407d85d70f5e071c374899c9017175c3d78427084a25dc6768ba1127e16f40e38991108a22c4403c4db0bed1a9e15586890bae1ebc4988069134e1a9c403899d0b7e14d41aa893f06c25202403c57b285a348c684912d1e9633d44ae8f990f3a0bec7e646a78bae03ec090899d0842109c2df86a7199912662f6842108461b241fb9347012207f424c80431fb615147eb4805a99e0c22155c93100d226f415587c29007109c21281c70bb24a2a3e1c7cb12ed0aae2508421084e26cc4d387750f8e26dc4c98979115e22c445d8361219e20fc44688610f8624fc8a286cd0caa489c4ce89570b7e142c15580fb017a52044cb891d216625b23e1c4a10f8626ca3f9c1630b02047c67844a389f205b408b927480d324c425180688ea70b4c92744a38942108421389911366136c2ea85c1094603ec090899d22b2142a251c4a1136617042ea84db084210943a985f91162220c25180a9129a1fbe1ec81e08ea712844d985c10baa136c21084250ea51f9e1fb83128f8733dc91389568f3f100418381f88dd3108421384250b7e1ba23c5c8570702162e17182ac80d301a448e4535884e10940e3928a80d314d40a280691242051c49283fd293d0d5621384250bf60d544578393072221ea034c6890a6a162c0a2814700d21f0c09e878b12721e844b1478b8f3e) (q (ReplayFast.packedGroup 6 0x16fc2e08b0a92a718c4585483d917e20f457e8b111656136c2e0824315cd253622b85569283168420a46e58dca48120aec15d004924d60ae8111037522fea6788be918318f41df48bf823e114c9b180af004a059c45bc58119e122261ec85cf0af2161404a841490df0c240b982b10c7a240a423c903056120162518804907b24c40af47f18b0224c49d1816329be30bc8ec806b0b420094048858482bf4e841d593a302c603240af86fd26e11fa636990d9129d1c162ec87f119ed185e00a8009026d113e67b80c31af1016601c8058866745a40d1430589ae21f2181c5c10ad610c42fc8cc509490866053844e82130f0c1f2841110ae432c66090cf196a216442381090e860864182421781620092084d0cb26ce19b43af8149042e185c08487e8842f0f2486593670cda433c3af8caf0666052418182170432248234ec6b7094d0c9e193800684ff0f1427285c101521adc34e8ce30b2a129c4448861107a09fa34ec3c5116222ec44c886104ff09fc1cb864284ff02a435b827e87770dec960415980f20dcc0d0402b880209a41ec893100561e7c18383bb29de4352015c159022200aa33bc6770f9e0b9233bc2e50fa6315c3828b75194219dc65183e50c86216442e88830ff61fb463a84e319121adc0548707094a11e407346778f920b9617287d1193e1c1434e8ca30bae21bc17288b70e0a2dd464f8ca10d3a328c45f8bb907a633fc64a85bf0bae13942fe88af2196449458f93670d9a19dc5fd95a7042a32845ba8c890c361adc7ce48bf8bae139447b86b719111a763e582e5993e1c145ba8c5705ca1f1c65183e511810b963828b7518ae0f1464f88b7194213941728ca30bae0f94314842510de190c2de85bf1772215c42f8c95224a433c4438121163e18044c9813d0aba315c3828b7507ca190c42e87fb116e1a7404e955701cd1a763828b7518ae449458f83e50c86215c0f483a1074a0b8c89d42e596ea327c62b8ca105ca2ee41e291250d3a2c7a172c3e10c86215c42e90cf0ff633dc58f88e1191202f417247058e0a1f4c45f433d867a241a45fc7050f9e315c38288b7194224d465183e5117e0f949bb90c117f6027464483c309ba104442e87fb272631d249ac7c90e0922fe55a81571911201e1e581d88e0b201c3e88807193e315c382826905a6528c58f8935194622fc2ec88af1176433c865913b10c218049ab83fb08260cbc6184935993e201c62b870529462c7c2ec83e305a609a44bd80bd03ea433c4578b1f0bb232242e087468e0b327c62b8bb90e0a2c7c6448cf7219e22bc42b88210ffa17641f085c109b651746cc85f9156a027449a801917f524d66ff897c8e0b32245dc870509422ad2382cc9f116e24c449a8705194524d626d85c11b5a0f0c13b8bfa91df13d44774807993e24d458f88b71912201c65085c109ca25345dc886d128125362e084e5128625063e58ca2926b449445b8c89193e170465084e51772250c651941311c230c49b6823309d23eaa403cc9f0b8232842728c57100e2c7c69085d92b820f0c67180c317f622bc45d8bb910c2104c1b0836918620fec87982eb289a328a403c8070b8213944a184a1194624d455a493f80c2060a49cc03d038124de2e6893107b20a7c20a80130df919de1c4910707a619dc08f936305d64bd22d4c79f0b5204449364935880a0c4c498c3d92b45249e3cd81c0924b0e248834923aa264cca07cc0af0b42057c1dd80f88c070f441c486028d870b4436149218fca222a33ac3d503960bac0b083fd274a50ec21f86748ed71dac9d3428b85060a2c1df491f8b3e4c4248ec3f7062623e608e80b1268d22de48e8c57116e2c7c1f18a3319120f0447c87c9194624845ba80a90c8621743fd891e924328cc2ef820f18620fec134807906ea104c42b885d227654c441982d30462328412f869518e923e658f8bb901861f246518375211522de1e08a331912247462b8807116e1f3c65048b789422ad445b88f916e922de1ec90c10c76027461890b310ba1fec45b8c74923f231c63a491d8fa60f023d9c7b322a913ce07c802480d31734279401f80d2007a418c0691061246e03495188fbf01a43ef400780d2001a3f4c0690fd100160348004911701a4445486b80d221aa30bc0690c2d21fe034887e8fcb01a43f247db80d21f6a487c26b07b5131e1ec863a83bf077c263459b814e135c2b7859a918f01ecab648b780f651da43ed0f904cd200e21886f30f874b943ee88fe8de718347ed45f387ae18ea1e0c3c1193d03361ec8514818f0b4c13483d90802072c6ab8e5d1b520ae41658d37019a031c4639428896f15c447843c18f860f045198c5710fa328445b8ca3096e4eec37a820121e62dd4a708c890c3630c43c086b7015224da25bc3c1100628cc3e18c5710fa328445b8ca3080a17cc37983d91b36217c4438993096e5812481c49529d91bce3e18c5717720f8443e8ca114661bcc5ba48f98d6e02a44d748ef8f0e451245bc4e5116e239e2eb88db912e17f2379c64310be221c3798992916f1704644487d98ae28cc45b887c918f169424548c18c86217c44388bf8c62322245bcc890c62225e45d88611b35200e3e183c1039628cc62b8ab50b860f1c4018ca109ca36b49da8ca317f61ec42f9840523e62384a6880bd116e2dd41ea8897177209a406383011bca) (ReplayFast.packedGroup 6 0x141427491388f070b6c05d937b0f8e0f642fa85450f0613a40f0898b082a350c8db92468f0702ec16d937b0f8e17d407685250f06085c2748cdd00da1ea4479478381da15149bd87c70bea21bc2c284e91a86491c89895ef0f0604da437c52501da4dec20287a510de05d43d48045115a3a3205dc2db26f61f1c3ba85eb07b217d427489bf138e078405889410176115c8db808305c21d324a0c9410ab526fe2f58557136a155422b89be938f0b6c3ba87c70bd617d42748cdd138e39fc3d287a91ca23fba4e3c8f508ae017c89c855a937f13e44db478386f61e0a479c2e12a9921be437831487670ecc59e478387fe1e0c1ec81c9299e405c967826b02ee05bc012435f91e60d7a4dec4e509b631224dcc089012d1aa61bd86a8936f085c2c249b58b424afa4d9c5a10b0926c6278864c87670ecc6b5435f85d60d7a4d7c3e5130126b668785fe9357351c6e949a9800652b24d3d3870c12336c84646058c0a242a4d2c3e513430fbc5c3499d8ad62e8a4c5c0af13151bde4d08a0106c627d2340c30909f21304326462b8b460f640e484e92ad2491c340862b133a1bda4d1c4550ef2155a4d0c36b06e22f224cfc5ff272a039a4cec2f52875266e3c68556933315ac2ff499180060a724c5c0b10561261e2d1809a930b1bdc264c4e9099125ee22b947a900b13042ad47279cae1932328c169014502361e1808c8c6f13c4328864c82bb059c0ae448b89ca2fb210bc0af042d0b6e402872705b6318431b8d09147a122c2acc5c11925122e2bc84f10bb217a432a848b0eb61df42fe84db17e215646124637900a1c9c16d8c6112f60f8c2ec85f52b6e28f431b88af219e18040fa813d017a37143ea8429a9ce260c3bc86df0851260e16384510d3657da4bdc96f12e70f8c2ec95b7147a17a431b88af116a22ec867887910c218048bb8981027a2f245fb8bf117ce1df441e844b0ab518de6b685fd09e7136c643448b87c6176445788bb219e21843009177130204f49258bc885b7201416d83998af213c41cc42db891620141f887270bb20724adb897b299e0b6c2ae8281271e17ec4338ea1027a02f406188b50eb61b3443c84f321fe48d42258637175a0c0461146378c6e0c04615883d183118de5da883d174513ce2ae83f11d421b34433875b271e030c05e8281027a48d44f284570a7633cc21c8a0909e50b6e4028727091625eca6795b707e217642fa827505b625cc64285e91ada15b4457938f10ce3a8467380bd018619b436687d50c6e4a0a4b9c5f509b624bc45788bb219e218430089730322104a16dd5b7144a17a42ec84db125e570445780c313ca1e8c6738cf308ae0b6a4bdd5b707e217644b789770aba0a049c785fb10ce3a8409e80bd116a22ec3ad86cd10f2218491a844b125626045f783f113022fd441e8be492ef17a41f885d91256339c42b88af130218c46b68be892df0f642d084f90b0a1054058813692b7136c512492b93e63674512448b900a122cae6857912ce17642fe8869115d122e39388052696256c45790cf219633dc1338cb519824d9c05e875b0d9a24ac245896789c257b2495d34b12b622bc86593670d9a33043ad90cf196a04f413380bd1166203c45a887912ce283462981030ada068a245c13d0e4e20140e485f5299e539c2458143246a115c041896f00f624ac73f496f97260c04602448b93be25bc91a8cf308ae168c24549739fda1f544b8c72d1f7525be4ef84292ad2355c2284967979e27ac5e6923508962f2c41ec43126fd1c9e4028727107a22fc6018d9d192520f66308727900a20f41f888bf0b020f640f285f504ea56dc423896705024e3c4338ea1027a02f43ea875b0d9a19b435386378df21c843938ffb1ff21a8431b94710dad259e1ec81e5117e16044b38c8512db15ac633496787b20794adb83f11262176426d892f2b8222bc45d80bd219e1e8c4308601027a25841e1840f06c224d40df80650c7a240c012496197ea15ac5f248478bb2030c69695c10786136c5f7483d900a0f640f2934b07e217642fa883d108e33dc65a85fb10ce2e6c09e87d5115e1d6c13482d32196537c89d8d7107f62282444c45729bd211e1ec81e518a615ac621483da19e22bc3188c4a900b211c444883d100a2cac4b08d0913ae2c441f285c1125e22ec430898115cd25864eb8b1112a6136c5938ae71632371458384311fb21cb47da495392ae0f942eb83c313020dc442f8cb7110e15b44a94889907a201457e48478df245c2402c80512c2211c44494cf180522262518c02908f22249d483d90bea259c18380b103c2011442349679cc228f464e898110be221c2b689658bfe258e26d8c9292c3201444493a912c2533c4afc95f12c5211e42387d492c320144b088892752128c4b1c9f317ea175c6b688bb10c242cc5e349619112257eadb895f12ba32124afc3c307ca175c4ae8a2506e215b465b495d8786136c6d6480598c2257444483d9100a02c4a6781e1179a2f3c4f58039008e2f2c03d94d6908f09a41698294900b257444484a312c22f3a251c5ed094620141a5895f108d25862f68bcd13d615b42218bcb00f610c47ed8e7b0106478c02f81fa92bf0eb4a68863c860f17b420090d503fa05b4183495d91124ea4adb895b1166203c5068c53181e040c1b389891885256e2eb86310bf6311c2b68a0492af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d41b7850c81eb2ebc07a8c2484eb2fc42508b8482a729b453e8a8901eb08cc19c408194c613c42bc93b70102259c07a85d7188626842fe88af1166432c40787bb0eb6561c09e8153141a31ac5eb415394e229fc4e28367096d03d66228a0f17b22a4c2b888a88103398453180810bae03d427085fd117621840a98219878e36b20a9c9cb130229ea07aca6321de36b426d8a95142235745ed40819cc2277c4b186f70102103c1e38abe8103216442f87fd110e17fc2b88a2713ea25244e640418176054c0208a010b0202044b38c4304ea314a040c5812bca1f1c10c85d70102134439685fd11621ff414d80f4889b5174588429b9f7615ac4b08c850cbe2ac207acc67153a25245f24081853603d42c095e50bd212bc27080d5089a1b3404084c50f1a4842257c29b01ea0f942eb85812bca43bc2078c770bfa11344578cdf0f462bac1b18ade889b175c2c085e91fda17f445790cb0e221d6c6928a17027a05a42a48a128433086463f896304eb15ac4b88fec8433321c58d82191565091e2fe89a11001088e2708c6e82a7280402084af0b02058c02a80bb0bea17440a9872d0e421c545c389a3039617a4abb85570c9a11443c38e570d02088c14c92e50cc1054e05d8a010bea174402084af0b02058c02a89a32946072caf282470bae054c4b38b9b0bfa0fbc45788b1116a043486587fb0d9a1eec9bc875b23b21a9c27584f7017a1a04163845104463e5c07280e322be09d4125904284eb1ebc1258dc1208e41144228481092e30f20a9c29b0bae1ebc2c08163134607ac0c295e50df209d429383e501ea31dc2fe80d5115e432c3dd844d0eb6388c7c4908723b21eb4197815309d613dc3ac880925160b1c31a84cd0d461aec85544af8b02058c4d1878d0d36476427b8450889b579412189608537175caf285f510be221c2fe892f0cd1091e05d8a010bea1744020858102c601544d194a303961f1c2f48c7f12c6271c2b585ff1176218412395770aae51ec9bc82c708a21e3406486810e2e578411195410531091e0b185811f12528c0f587c7048e0e043c880f52246304485683352085091e2c081850a4e421c14d90ad0f1a091c854429b865e184c4068152848f421c22b877d048e094482140f586c2104a020c04101ea01543d4879b0f4a1e3c2ae8a0101761f1c2f485f50ba20a6c268872d0e2a17fc45788b1219e1ff429f844d0ab648d42d880bd0a363adc257451babca2cac9c78a3d17b222a4549444d827a14f42268cb5095f294457e89d728ba254c570444d965625cc630429b826a0a6c27086110a8a13847a48ff51f963dc417f818913e50a6e09a85f50a363d2426d8668808303d43d2878f14021f1c05d85f52752280402a85e90ba21134302872d0e4212bc0fe81fb0ab60e841d680cf019213e414d8041052d12be0e585e90a82125425782b121aa0e841d693f70535181630284e10c233f947f7861108be110c7ec46119fca3fbc22f846d1fb200f473f4605826a31fc28d895f12ce3d22226c1cb0bd2151429d880503f503d605d8a01172a57943e38ba5140603d4495875b06a21e3463f844d0bae18149ab40f5817600045008b95026a57943e386f90bd209d4501892b18fe146c1f280f51346155427b82c708a23d3c31a869b1e9a199c34b88cb099a1134268921b021911363a989ee81eb24ac28d8001026a17a429389b712ee15447a380f50ce205e4226832910e621d445188cd267e184439886971ea21e647a64977826a146c69485f50ba20154258854912ed24ae2b585711256274a4bbc13518fe146c4bb8f491773136c58049ef940604d4af289ef18fe146c87785d71e92136c5cf8d2d160127be2b58571138e27bc4ae8a1e972b1f1c9d48b95174b25c409a8f4b1fda138428d4b959406257c5c9ca3d0ae231fa1aac77506a90b6e2fa82da91932e4c5ca845f11912e567f484791cf92e4e7eb8fdd08da39ea5c3c4b527451ace0e686b2967b00f402381b896130b849664a31a6f61f52500c5f514021f5250bc1bf27ce06ea509d5e5142615ac31985fd115e22c486787fd142e339c5858af728ba292a50bcb1b0c023152509ca131612197460d4a138bae17f44578ce7148e2b7c32f8b00940317d42748cdd26f627b61708fb893bf31145d28c6909422a7a4e3cc87156631542508bb6936f02d40338061136d26fe0448e58936f3c3c73180d71dcd26ce6c687b111c2451439f91f3097e449c2a080811fda459422e8fd892830f0c21148f38f6209a46de486f87b2009410b811d03d11fbe14d8299008a18f216dc4e905b51e0e4c581e085b733747f640bb85b60f6405d85cf199635543c1812102ba02bc0f447839aaa15e43ba85eb09e2154403785cf25fe332c1ec81ed023204c20f6c3d9082902ee16d87750176160469281ed29be26d422b89b683e31764adf41ed85b61dd405d8d2502ce085c09e858112221f1c2fa81ed023a06940ae863d26ca13a466e87dd2b6e02f473f8fd91fda07c423b8b0683db0b6c3ba80bb1a4a059c10b87ee81770b6c3e387750bd617d405d878310de13a466e88f300de250405892e501063d247f68e7f03da3f624a0c2db01761e0c43787ee91e70f642a881e109f244e4033821690df1f1c2f585f501da1494437806f042e13a439f91311cb2130c9f1486f8f8e1dd42f585511366) (ReplayFast.packedGroup 6 0x3f2c0cc807d049e28644f087e9143901ce02087d10bea13a414780410fa201ca147c3b71b2a524402083890fa21f2c14744a392fe3ff42838fda892732bc7e6428f8bea13a466e8fab1e363f2c1278251049239fc7f78f970f1a31cc249828f051a00047f981df278d124e8de9244876f022402087d10bea13a43a68cdd0bea13a404480410836396473f8fcb051a09547cb43b3839a44fa1abc5c11449013e02087d1009d0c8e891936d2682452c9ba949683bb12b42dd41778c423a8a027c5f509d2013c039ccdd1f71019e8db8067129901660328660809f010402c83850bea22fc02787a509d23374044960c809f010402c94cf094622fc20c92ff2b6e0e140e483d1009e02bc146832303ba10e422b807302ee4852039c28d013a01041c2839b0f960f44a4883570f0e0c7c1db807300be3e42039c457076601cca3d807509a2267c07387fb116a17f42eb85d90c6615b44ec43b38ef2115c2f485f50a9616ec249898486af01041cd949108ae0a341c2855700c23e42191c5e9082a0c7419185a114121e1c22b8550809f17a4020838503920f440f385a1009e0bac3be8357287250ec8e28550809f01041e881e70b4a168c2d09347299e128c45f85e929ce0e6c0e487cb0bea18d43bc866708ae1984a259569009e46f41d946678bd222fca6784a300820f440f393470c6a1e341cd9491070a5334a8646358b4226d498e85508c0b0184a66413189e225ba02cc1c900820f44098805904d20b441fa9107225e1e443d483890a3717a428d8055077d150611d8177113913362d9954b077d0166020805907a2469c2e79111042e15e431b865500da01843c687912a19026e012821701350a0e2e08bac848309ac48140598c0a18ac0208131176a56dc0e483d10bd20904897877d06fe365456c896f0bb217f445a87fb00b20a0c3d284cc850754348e7915f00060a0c017855a848318145da82410b0213364ce82da848317a4302862b008204c4adb83d10bea2b644b785d90bfa22bc45a90cf0ff618d4120841d07ba07c40f980bd027a198422b94cd09d21d32120c7cb07a2106402c8241099a15047c84241aa1a09048e7405980ea01649b946618ab61e3c2a946358bd2010420d87910f521e9ca4c8551230a5714812462b89ca136c5d546138ede1ceca1d45418a82229a302ccdd00821f2c09895b70e0a1812308c00307a20a0c9774605ab6e2cac4a18b268a83003405895ef008a18ac0f4451baa9615442aa84572265133689187a50f1a19f489a8556826301041e885ed07ee33b40fe94d1131605b49a38131008a13341348950899b01041fb85ed03fa262c9a383d129a233b40b68131008a00e486a93a90bea133420d936d1f21133601c84e9259911461e58a90889b01ec62143558ae2310a199c1030ada0ccc2fc42b9901e068a14dc48108ea3b2204cc57910d1025e5cc8cf715f5016e26c89428083016c04b804080b745c49bd80418572016c0208099024e109ca73829a8133010402d82b90b0202641c3960a8573016c4dc804081eb30246038431180902ee366958280b7016c4de85f506a9025e02080bb1aae539c15c82d304d217d42f4800f012e11442e894f701ea1de422a80552422133c359830a81eb16044dc4099a9ce0f542f4898313461b7c22a93ef02c6059c04c8e570e421cb4a61405b80b6280400780f48537008422840f5940202ec14d80f501662c442508ad881eb1f1c07a85d714c6113485d85fc889b1334535435589d227b214dc05b00820a6ca73802108a2088439789b88537016c2fa87d50bda15e4278835480b7016c14d851b0f8e02cc2a088b10ffa11322a0c5c301662c444978b2a8a37146c2fa8a308a7f0f941ef8af28a7b15ac4c9451b80b60a6c05983c70a36189c56c451b8536016c42c87fd28ba02cc588405b80b6528c02d80410d521f1c730829b078e45cc1e394490b861ff4a2e8c770a35016e892805b22e1146e2fe84f58bae324a02dc29b0b86010402d851b1161016e02086a9115a1dd48a288e10082539c27a84c3097208843aa8cdd1ba63f947cb8ff50bfe3f640008fab0a02016a28dc7fd2c5a42d404e80fb0eea451447094e709ea12e42139433011249cc96644af895e2aea266c8af219e33dc52844c589ca136c552429b81760a6c02084c514021f1ca7388bb10c213346ab86e708a21de434c84550d1608f425b44cd957e29ac45790cf25422942262c29b1176218402080bb0d5212de4b48a86895f2afc4a78a6a853702ecaf280bb095e42ec2fe85ff0bb20a6a257c0bb0bea12dc26d892f095e1f1c3ba8a9d0ba213a44d944af953e12bc55944b7952a2a84257c4e113310ce62788579276d0a6e525856b148d09d62e18a9082a7300c64e93df157d02062eb8ec480e31ff40384041940202ec0208081001e15e43e381532712298c27885e904ea0a6c4578ce715f90a6e4b385fc84eb2bfc6268b9d048f136c382415394c6003c3e380f502a60f1c123865f01662c042708dac848f2b9c4238b8282a729ec3e3800f01ea298c0a9884714d5054e5248a4709a6090a07acabf01662c4c2508ada8103280402084f10af24edc00787c7017602048ec875b14c603d44b381530bae091a0a9cc4d17b22a4c6088b9d12920b9c1b2887081eb298c07a85d726ae242c4438c770bf903d6730815304ea)) (q (ReplayFast.packedGroup 6 0x137c580473986ea1ce23dac18913191ce6207885710be221c39c8c69162615c42ec8cb68e73175c6558d6d0aba15c463188691601026e31e809a8c6f15e431b41cd839a1ce21c6c36907191e8e1f488648dfb047437e403189c600c238bc5c31b5d19ce2f0871680af015c3394349869252423bcc1c92ae10c6618c89a88edf157c68044518786114229fc3e30a7d1db60278676897b0fec25e475987d635623a9c5e92ba11c5e2c18c648def0f8c69946738ce620c2374c3e305010b161ea82c48a97134c50d452389b2134c63e442987c20f941f18ada86ab0dac6114327878e2a9a0aac5d9120a20844588cc126ce32d413385fb0eb61b3409e80bd0dd103a60818988814315c463e40418b8216fc641402d8dee149c1aa84290a960a0c01689e515b217641f185fd117621844c08bc117062eb497f828301021d6c06a86cd07c617642fe88af219e07ccae0813d1176218445a8879017a2ed42b6804116620f149de818d246a1d645d1402d850600b456c85d907c617f445788b11176433c3fe886103e61c5c535402d93ce273c1f185d913c6244c4e085c1010217f4ae088af116222ec86787fd10c207cc85a962d0a4603a40288155005a0284193454b973610a61aa86f708521704ae98a632b6e0e6464944298a9610a447387528eb3112c68a47538a9610a41aa86f70ea5184e3be86128ea72cac2ec88da8e2f0f1c85a81892779152e1aa86f70a96170c2e0934b15ea31341cc8a8a8a971c1438b4437886e10d4490442986aa1bdc2a5835707c2275c2ec95c10bfa02f445788bb219e21840f986bb027a28f44ee89431472090c3ec89f313964bfc4d584288a971bdc50289d10b821c121aac3550a9617641f18753050617f445788bb219e21840f9813d13ca2e2c4c08755971e23945c147538a960d543a98a250eea1d5453186552b6d1d561f185d90bfa22bc45d90cf10c207cc5c58981027a308c4728bee8ea70d542a587530bb2170446d475387c617642e085fd115e433c0f9813d0ea627fc472894113e51d4e2ec85c10e9b17f439dc8bb10c225a22a5c3550dee275c44b85ff0ae22c1a1aacb9b2b9a1bdc1aa8afd07da17642fe88af219e07cc2a58c4a8bd7317c3568b588a9704f46aa8a030bb217f4458888d141a310c6aa88e50bd62f5c62981030862142c27585110a962272397d5cd0bb217f445790cf141a45dc60747178dee2bf238ac7c717811bde9d483548dbf17042df8a1e8d770f8432146ad8d6e1c0a353c6b70ed91a5e15881fc8ccf0f148c4464f87ae04a40f0439f8ae2231c2e087f70ff6220c45a935c86ab0e7c34b864f0cce175c50686a70152170435687fb116a0d542fc46ad918e310a353c39f1895199e3e38c608c9f013c5ac439f8d2e1f1c027839f0b82199c3188629117627743278b4c8ccf1f1c73086670c8628f442e87fb0dc1199e3e38593809e2dfa1cfce61009e0e7c53195d91b5a199a1cfcc9316d628946118bad0c520dac2c995b7073e4bfc1738bee8d2f013c348c5f505be13a47dc467da1aa0eb44c38cd48ce3539c3aa82708ccf2db455490bd18991986261821d0fa9076652c81d88a371e443d4855680c7008403145118f221ea42aa42f384d20bca266c4cd0a21009e013851b1d71194e6ca94a88693457c91883490aad152e19185e922be4f8c34194150a95016e2e0805a8c7f1b4c3f146358e762302310c7b5275909367d6824d1f3116d606080bf0fc90bce11d82f31aee0efa2a5c5eb0f82156a28dc6b127f10bce179823d0c7d14463d886908a0f17ac9f145019f5646a47e544a989e20edc1928082876f00f401c851c864b0184032932a809b05bc0264179a3be02d40bc416d8bd207f40b6830885874144838825120610a3e835905d08ee3aba125c3bf099a1cec2aa4179a8d205e206bcf091d5a092c2808f3501ae3c32125cf0701ae3cba0bbc24b051e05dc16182491d3e140475342c39d321404749428f84aa093c80c90150a02404a125d021051e18841258eac851f410481d8501207106ce8e381b304a2529a0d9cf9b04923eba027c0410fa2013c3d487a50b0202242fa84e919ba58320c0c1811cc639e40cb8e8080e71864356404f80821f4402783d10bea01cc134839b05a20fd40d98389076e0a3c19284a9058612e42f4936927de0d162da84cc864b09a43be81691a4a06f4185803f2b010b0e02080730bea013c3e881b307a20b441fa83b7051e12a41c485e919ba55dc19282c3265a53042d893ee864b0b4449e83251d36194c1a244a9898634f21dbc26929fa021401d8e12851f13a4288838907ea0b44619828f0efa337c0b48d2528da06f401f915a851f14441fa82d104d2210c450816728f506ce020807307ea0b441cd826907a20224147841d225e1e4489283b703660b0c4508e96876f12d42f4851b0b6a1542147c4a90a221a0c883837f0f224574a2a407380821f442fa8073051e33b41c494b919ba13a46ca94911f9639fc1278faa851f01cc02083d101120a3c28384b5076e152c2ab878d1489141e147808900e601043e883d1076e152c28384e509c2286403c8ea91d620644735454b883a44bc1fb944a8a0f141ca48915f2429141e74d83250f1a194c9688556876f0104147808906fe1e9ca489024851f01cc05e80410fa21f2c20d80890bea13a466e82db1cfe) (q (ReplayFast.packedGroup 6 0x2a4467939689df2dec4a18b30895f170401686770196175c2b385fb09b6075445a87fb0e5d07560ea912503aa136c01686770b82175c2b385fb115e432c65e87d109de0fdc26d85c10bae159c1e982db095e2e0c1998515176912be2eb812f18020ccc28a8c9a85b70f4c897837f03920bac308831f0f360b6a0eac02d0cee17042eb85670bf622bc8658cbd0196075457882d108670f4c89741d5805a19dc3e885c101962b640168677019604bc59340bb89b60f3421980b903aa1f4430d80bb14bd07562e085d70ace17ec45790cb197a22c43fe80a710e240749cd81d501f62d344408b7088671f4429183cd0bae159c2e085f7115e432c65e87d1095e13d4543839b086513d62e084ef9872250c5c744af87a212bc168912e895f0f343e885d70ace17042fb88af219612bc2eb85c10bee22c43fe80a7203a197c0ea80fb09de220464d8943176913be404812f180110ce32f8bc6879b00b433b419195fa032e1f88d1e81170fb468f402d81162894016937b011610cc1e6864b009e1f9406581912b6e13d48bc856d0856320a0c8c08b032210cc1e6804f0a82015403140cb8116013c21987e5079a192c01684ef0c6e56dc100813d0fc645e42eb8c2506d6032a325c3e507be3092277c08b009e10cc3f284ef079b0f3409f9170879b00b4abd84330c6e022c016819102de324c1f295b7009e0f3439c4637801e00b22a0c7e509dd08961f283e3162505be3be83fb03920f5c1bd84bd05d6539c1dd85410ece09c40b783472a5a0894012831f04de0c62277cc2316221b0464940cb819631a21e6c3c507862cea0c8c4ef011606440278a5b079a00b431b9125149118de2ec83e30e1a18b4540885710be1df486788870c0235b409e880d1541064604584ef005a064489285c3009e2b2485e83e507be2c4ca9a8aec89df04fc027808b005a2d4c54585c327161ff48928af50bb24e6c9bd84d102aa31320c8c3c70b8617641f181910bf632dc3da82808867022c09f8c4a879b0f141e38a5a827f022c09f8a24873301e41b681a0827f00b4892813f0f96022c649413f81162c4404587d1191e18dc1e684e507320fc40e385d70f5e149c2fa9219021a07c43bc85fd0d9a1b4436780bd089622c445a95690fc621e424690ff0502211409f87330ed223b4277898f18ce21ac219937e8c6f0fc404587d1191e013c2fa8a63017213940f880bd09d226fa28fc51f2735152e9c58b688a3f13443fe8154815b1adc05644a78d6e317a216c4eb10f502ee05486371df1022e0169125011502b61e295b3072e02b2045c0bb0116275a010c02108590afe21890988437277468989ca8177136c04580bb009e17d4274861b147220047f84141878a348205dc08b0fa2013c2e0854b0bb217f450688bb10c218b44ee408b81164dec016408b8a3e022c43a808b165617042eb85fd116a1fec370804f1599022e28f8cdd0bb2147c02785c10bfa22ec430808b0176231c6cd8b5a817700b42e085d90bfa22d43f687fb1162220c2fa8141015202ec6544141809e17042ec85fd115e433c8bb8b4f06fe15043be83f50b8217f445a87fb009e01e4073809d1a8a3c540e483d30caa2dcc1998b4529ce0bac21c87672a5a0afa045c51f005a17042ec85fd116a1fec37085c10bb217f445790cf04ce02fc8659367198219b43ad86cd017a32d409f8141027a17d43d79177116a21e444381c7009e149c04586cf003a55a4225848d10f61ccc3b488ed114613bc41e8b49128e0eec43f87db086e2ce435a874304361a4c325408b915e433c13380bd196a04f42ec85c110760eec88185e91682022c1998b6e81771adc25380e30e06123405d463396fe1adc654451f8b8200b428f86330a3e013c45a87fb09b61cbe3708acc8a3f17042ec87470bb2013c01688af116a22ec86787fb10c245dc3e884db0a3e1cbc29f86431699147e28f8b7f118f18b4630451f8efa136c65a813d0776147c460c6e116b122fe86590cf196a35c409e945491530fec8cb4633abbe17fc2fe856d001e18ca44ec7d115f921d626984d91609147e8e9851e90e715c40078c6e85e7000c17947178bae338a0c8c3c710e61c5c9de8813032233ba439d0b5078e1c5c0cb93bc90e334646898b4290ab15c454e483b915e433c8bb8c3890371adc26c881b10764d6a40dc5c1110e21549ae46378d6e2aea2c9cd1316fd02b668980ad10350e7e1f787af2b5500b61cf8bad073e00b431b802d10e217a453185930efe56da438c873073e00b43e58c93025e323a31bc7cb1925164eae983cdab6e0e64531439f89b621cc1e68593015227945df86b7073e2e8a2c9c3cd009e2cc21e6c8730b8200b431b87050f96164c51e8ca916560f342f68abf10e21dfcb0145938f96164a438c0a90b821c142ff9397017a1b2445a87fb10e118de02785c10bae250c3828b270bda2dec2e085fd116a1fec054863690e71f4401648718152275c4638b0690cb02a4afc48478bfa20c62eb8b2a901b17a4a9c480993ca22a45c146838d065052402c70710031adc4ee47f78d6e2b323f4c6b7169901360ba804d0629007686590cf0bd23adc65a801d19811de62eb85fd115e433c2f48eb7243232d400ec5b1003918de0718173817a5452031c1c90b9e18dc3bc862102e61254031402d98ee00b23f2c3c516d51f8e2b896188f83) (ReplayFast.packedGroup 6 0x1abc63c447d8b260a6e23e829b063d11f6237847b08fa3b322f5cf4b1e72063c73145939cbe3b5a2c7c0ed232509167ac82451e76063c7324333abb60cca178c5c91ab904561788115266d15ee2bd88688a2b0e0428a4541977a08cc61b44cb878a132a29cc8a11cae16042f480330e4d148e1f290dc8a2b05a49f245138cd622fa1dcc3c7077113d61b78fb287ff0ffcaa944d585d60d32104c3ff229e4b3c34187c48217135408541138226048c0124207840e082442842918da60a42174c21f0049001e174800689974d6c7178666899317b434b44af93fe1d9451944a586de270a216c5df038e1ebc2168ce686d30da41b789e887cf0f541f34259946e1f3c12c444d86d227fa1d2cdc713fd09be1d2826f263d0ee69ef836f0d550cee3b2833a87330f841b182e70d7a199a1aac0a90d6e0d5441b435f932e05d4a9b43558b1a23721a7c3630f450cce474829c863f425485484771db10c36a6c867f1a71096651b87d304b21f2451b427d83920f644794259947a0c3451c8a25141a28dc18f825913ae18ec1ec834e84b313741f2833313ba2004054864310b2217444c87fb0fda09f4073825910090cce34789e507f60f940e482690666215c42e90cb2a6220cc3f6936706aa1bec118830113e60dbc989825e86ab1c1c34a8a1a8667006418089f2863f27fc5068a25063e275c199834f8c362004acd8fbe866717340e483d900d2161420a89e5016202bc26583b12916432ca528677131615f43409266863f289426e89ff07ca177ca598677063e277440080a90c5a442c43e885710b21b4436780c1017e433c8658899110632d4660827d094a05243af801e863f178c4ff948b003a115c2be8ce709f2085c860430d944a28f450689cb05df0f940ab426b84d628f216dc9d7058328f4519826ba96627fa110d5031909067e1aa8c4a82f70d9c0cf8d188037006c0658029005a17d41e0856704d6308c625836b12f21f1c64740f1828e0514576401b8196088400d80f107ae1ec4186877711ca1e148a282c10d0503c613580cb005200b43e38c890ace312c5f7844d191d006e07882eb04420f5c065802d0eee23943c2837b00da05ec8df801b2a5a1d441a740f1819600a401687cb191203c4ae995cd088e2fba136c26d14ea040c550426d81fe04045f4422194c600b4014826b1912088445d88611b36312a078c02d005209ac6448221115e433c588870f1895022e1bd82eb0396022c078826d28721d441dc426b8f96032e01480cb192507fe2b385d707d61d9418c858f10cd032e01481ff005a09ac6478c890ace032cae695b714c634242268bee819709acadb8a630f12032a135c0cb005207fc0168c89044222bc8658c8f129e44945d640cb805207fc01680cb2ba6323c64488fd0ace433c4578992819700a406541ff8052324c016802904d632242b395b70b1e163417781ff18960b6c5f78cc718460c6665e8147095d0b6e01680291912159c2fa89af10be221c33485fe83ff09ac01482ef0b1e56dc0ff8789162107fe01680291912159c0a288fd07e2433c0ff88570eca308c6638bef135e0aca135c26b05b5032e0168c8901962c42177c2db005200b45538c891926159c1ba859085730ae440b42db80520ace3e88c4a833f03fc0cf413b87aa072c1fe837b05d64d448c1831f287650e418c82b3027500a616d802884d700b433b85d50ace225c2fd42218baa341a05dcb2727762efa045c1cb01e20dec11093dc805302ec2e0802d0bea136c045802905de19dc2ea85670bf222bc45a88910fda1f1c13580d30dea0804913813d0eb614e422584c884d7186c26d82df16b2317c2f586b704d641ca014c2ef011602ec014876d0baa159c2e084db0bf222cc4078399181d00a69dd876d0eee451401480cd066637443c243338b82136c2ea8c5306662f5a014c76d0baa159c2e084db0bf222cc40788b10ffa00a427a408b85de0f3405d802d15fa159c0a2808b21e6489c0be878f1ee50bbe3e580ba84d71b3467042218f620f54186826b07fe0bac0e5943b0442087c17783db228a0d7c19f408b8b822bf40458b9a89eb2f5c7928a9089df09bc454444d86e225e205dc0bb05b700b433b84db112e24b20eac3c516fd06761e283c31689064631e830c8277243c28940bb8176318405d813b0c6222d43fd84db118104ee0c880bb005a19dc31888af219632f4607802d0b8204ec1fe86311166203c1ec802d0cee159c2f881fd29a204f40b5821703c203ec226819c819b0ff40664191805a02ec33b8c59032217042b385fb115e432c65e88b3101e0754607802987fa0dec175943907aa072ca1d82b3259e05ac0b8813d229e01e40ce80fb26a20c743ab8cc9043e00a418641d597ae197c54841918b8204ee0c88676817717d405d813b09b61f4430d863309d23fc209dc02d03aa19dc09d839b05b6136c2e085d50ace17ec459880f116a1fec1cc8b911e46022c05e927d15e50b6e01687d10cee159c16d413b89b617042ea85670bf622d43fd807909de4eac4d6809d017a04ec88844ef80f217042ea85670bf622cc4078b2b028a06841b98c028733051c1cc41d5805a075455f867719fa22c43fe859283ab136c2e0876d0baa159c2fc88b50ff62afc05393aa8177075405d44af8eca22520eac02d03aa12bc89286770fa2159c26d85c109de)))) (q (q (ReplayFast.packedGroup 6 0x10f42fe875b115e433c0a74303824e2f0456c837706061db21bbca6b19fe2ed2181c55f0b7e0fc4a59828110ce04f43ad8377171d0bb62b58702824f1f44093414f996a0e4c5c7412795b2049c2ec814e824f29ac2ec811f19fe4d1c5d68bb516622efc04e86b7024e2e8a104c7cb01b5053e5988543177d049e269830281b70e441c3806d04120f5402780db024e161c3ab8dc31a5e0bb40dd893f21c5036e03680db0cea2b6206dc2090eda175402783d5072201b408f895515b22e6c5da80db1a9a2eb40e383e309da136c2fc881f115e22c409e81510296053c86790cb111a2e3c3aa81f51a5e2f0405f87410f5e3304750850910f619b43ae86a3086d082603684bf15b219d497f8677198e2e3c6e390cf10ae082233acb9b0cd702cc53544bf80da2b645cd8b31078a0f8c06d8bb50bb226748bc4427878a10aa1c8c01b13c908265cd862d1661036e2df8bb480db01b406d820917062e6c67686770f961f441c886750506175431585fd115e432c5e08cbd171d082606d86930f96036c0368b9a81b7036c03685d101b6300c213804f097e01b406d82090cd619dc2ea83890d160f441fb85f10fce534486a800b017a300427288f70da61c3c35882110876098c81e803705391c3eaf2812e8d1712fc213806d01b6013c104891d0cd72f545ec8bd118b213944a7866b121629c444385c30bf919ae896934b225a2f345e784db0abe17dca8f88af1e522f0a213c68b084d0bd639e82f4884f12fc3358ced01b619dc2ea82090e1e109a245c4db0915109e53d871509c2109a38ac5c327362d144a18b408e1f0e2416e834c8d171f2c335c0db00da2f5a2e8c7cb17ad12fe06d8028884f45045f3812f17c50d361fb84fa841301b406d87d117ad036e1a680db084e08221dac8b10edd0d3606d87cb0412036c036834d05be2c544568b151f4608cc607434d8f8e036a104c0db0f9601b4386413f86f61ddc10440db827e036c1c383910cea1a243f39427043e1e640d9431d8abe4e7213bc5651881036e0368c6100da04fc06d8277009e19dc69886750b86303c62987650abe40fa13bc06d16b2175c091c9672735036e1a6827707ee33b41c183cf039617d41c886750d121f9c2f8800b001a048ca13821f21aa50cc3a887570f0e1e6c3cc831d0382332427e85d12a820ed42608d7f097e1a2c06d43918fa20fdc16e910484ef0e0c875811f26c609dc2cf83912a290d3654887f304ee19dc630811f1abe167c87083d703ca314c276855f189657341c38c0f0eca19ac3a0834d075607f409e87d71126310c446956e869b0e1c1a646a9915e432c65e8c0e827f1aa4036813f0e1b006c506413f870a006c4e5813f07ee13ec1e785f12a2a07f4a6880c908724d1c392928728f91c0e27085f88d5301b4065870d0d521c0a386c0cb141e1f440658a27005a28d42ea85c309b617f445a87fb014e17c451d85b982e616e2381c5c30d7b04bc51c46ab89ca22f49d346a98fa2283234bc4e1273500a65f7802913e51a4e06589e48d07006c51e468189ca136c5114359abca2a84559835914b9109e4708405070e0c4c21f9427084e1d44477466b9a3a546c499435989b618a209dc5c307ca42f2036c06d06b204ec335876d170617541f0865514f62fbc49885c1062604bc2028c028cd70d64036813b0ccf2d0c13f8bee827704ec3b682770cea17543338a6b171e19a61ef86548ccf298c2ea83e10caa19d454384e50e9919562e183c7085504ee09d86550cce2cc453584e501164e6a333c13b0caa199c045c911011519561c386548ccf1394aec8a63084512be55f93a716fd0d660368359170612bc13b86670f8e2efa333ca6b17820f1c2e18b9f1b5912be5df8b310e2a0f94321885f110e18c45d6435980da0d643b6866718021f1c60184af2a3e22bc7948bc68ccf01b41ac82770eda0f8433387c71576055c647466787c2199c55f81571925199e1c38d310baa0f84af286670abe40fc31d875b0eca26ec543466795620f1c313885721961c4465e875b137630aa1acc35918021f1c20491d50c4e217c44384af980618c45f7435980da0d641c384af0cab047c9b188e107230e448f08926895f1f1caec862710b21ff45bd93a715750e46aee936286b301b41ac81d507c20e443f983d70cee0794adb85d522ea45e426d844d8abe321a1c8d5d90c4e01c442c4359870e0d6433b839107ae079487595b70b3e43841e08b4d0eca570c04043c18bae0f841e286bb0c5245e442b84db0abe432c65e8c1c8723175c1f095d914c6189c8ba885709b6432c65e87110eb626ec61143598bae0f842f681630fe65764313885710b2217c86587fd110e1c44318875b23d657948ba84e118c642ec6588b5c8117175433b406d80da006c4f289f309ca0d643b685d506ae04bc2fe8a3d1176022c430844d08250d6627285f5005a0d5c1e085d508460f144ee413b8bea1be420487d480db006c51c85f513e627941f087c7147a1ebc2eb84af07fa0dec17586a9078204ec51696050b7e13b431d886722f2272c3ad8391078a453c1ac928b13ba05ac036848d291e0c2404d413b9a121d5c4e5813b0b8642f44ee44af944a00b41ab84db095e020231dc5c31bc115c609e88f085f715c4693422f9eb60bec17f901f045e41ea31bc15b2a7518ce2c38381037918461fd944c8b27) (ReplayFast.packedGroup 6 0x47c105858102de0f8c2ec84ef05c6075428988af19ba17f20eac1d508562df2229c21b02aa50fc08f84530f96082c33b84bd122e17642fd88af219e371c60744bd88061ec41c3811f07ae072417584bd1a5e54b4349445384360554892943f070e1764229867709aa0b8c2f288af219e371c63082ad181d17963b785fd09ca3142051c1550cee449410d84d516b6124c1f8886729660a043ad80a3168d13561c3811f268e432495784d50c21114e10d85810bca086c0aa816f08a60e1c08f9125268e4324308d26b2a1517962ec85f5137a17f445790cf219631841f88cb50f7a10f4ac7826689df16fc5b844af96e6157c5bb449396aa157c5ab4377827a03ec45b40a3827a028a1a1c3c52395001e2ec85fb116222bc0e38281278617944288051000d082e1c394e70b021dd490286f10dd60d0c33894950f5905561bb84ef0bb257940aa85fb115e433c10d8387092612bc53083f110ce32d43ad813d0146295c0a886770b02082a257c5d90bf622bc867937b0cee371c8798a8689270ddc27785d92bca05542fd88af04360e1c05984af092619dc30882eb0d060feca268b5a8d070bac1fa863fa89a2dfa308c5d90d1617ea249c4af09de0ddc2ec95e502aa17ec457821b070e16043748b4d09262dfa257c4ef01660ddc2ec95e502aa17ec45790cf26f619dc6e387cb21e62d1a1bbc37709de1764af281550bf622ec430862d273a22c43fe88af219e086c1c386110cee2a446e383f5150e0baca2684ae8c230ddc0aa84ef04360e1c2c086e90bb24e74af28a8707d20a0409e8abf0416219a1bbc4ef0bb257940aa85fb11762184316939d0f962a420aac15506ed16be2af8b7082ab0554558856b15390ffe748862882ab13bc0aa87d10bb233749cd4155abca4e2c40987fd0bb24e6c05981550f8e13941ff8c5082ab22c427084d10166086c1c385af02aa19da2d7d0cf1b8e48946048c5505d618420aac155188913be277912514a21a0c3e885af224a2c9c272939b0c7e20c2341c5af2bca44943418a5104364e2c36f87fd0abe216433b86e915fa1bde29f86428dd31df432846df95ee04ec58d46838b5e449431fcb1907ff157c1ff45afa24a294410d84ef014a4e742ea86770b0202e477a44efa24a2b321ffd37b0ced0eee864926a874b219493c8ac8873b1cb4171439b82a21bda16dc2eb2382044c0e7c1cf09dd0b061f48c0e856f30ac65e8c9c84d716fc3b784ed245d086e10d82f704d617d41cd82c1060251042d782d30faa1e1415b83fe8583006c10d82c10f8e013c16d42c184361db42ea801b0c7e1a041ab85fd115e433c1d289d684370e743e3868305820eec663863f0036275c1bd82eb05ee09ac1fd944d1026086c51243bb803600b416dc63f05b50b061ce87c7003628f4016801b0dbe581417b826b005a18fc08d801b0bf622bc86589d707e20a04660813d0eb60eec16046e59d42219c9e1953305011aae60886e518151a7e3e38b2a873b18fc1ce867580360f342ea83571472275c4ee8a0d144a0f141f184d922e90e7600d8a390c7e0f3433f85d505ee09ac1fa801b144a19d41ce467f8036275a33ac385219e371c4ff82eb0f9619d233cc4e50cb919be95388b0861b5364186867f0cde19e2349c75112310d1e3b383468d1722c43fe88af2196170c9c58b4d197a2dfa31fc2f7224a09aa1c1c5d509ca1c24a52426b87061f44036812700820e0c00d87cb0baa275c13594f9115e1dbc31f8cc70c761a042fe426b84d6275a33ad44d147918fe515868f145d18ee2e189ca8bf33274a598c2a87071c3400d8041024e17e431d8383147a52cc4ff8cc71396170c1e385a323950e0e3e383828c77149cb028a2d0b7e1d2a2fcc01b0a9701b44eb43838082049c036801b141a0e0c1f085d50a96168e2b28a1a8a9718ec4e54383941a34244eb8a390a4e581451685bf0dd218fc09e8151147a23944ff40418cee01043e881270a96091c1c1454b80820e0c093806d0f960fe6595805b164d0e0e1c187d100810e0e01685f90082049c036838314c6013c2ec870b0e0a082441084c50ffa152a1c1c04f0bea43ac08f85a30b7a4d8ca0e95690d9a0e0c45b813d289e08246484383809e0e0c1e783f905ba10722fcc06d162114f65938acd0d562942284cb27025e2caa020c0410ced12fe4a5897c8723006c51040418082049c03684bf07221424123c5c1048d14263e3804f2b76217c4438631165512fe1c885c1048e2bf21c8cc4b162217643b687e51a590dde5b0856b16e1024604880248607170c52840418cee1db403681270606317c0208377164d010659392ff0082337438243778bb257646964303824e01b4181802d072212fc698853d005a16041c3960b0a120ddc26c83268a7b298c0168581070e1dd434f8d312c1614241e390ef064e2ac454384df086215ac32e9081065e4272284ca6309ca4b6a1bbd5e50fb2250c5598a9f06ee2aa225fc39125fe56dc1044391897e0f8452883c70822217c443802d1a620e4225fc02d0b020e1c97f811f009e0b7c30d85f509d23374b05906f1eae41ac82e87f70a062c2a1c9c5fd19c61f021c8cb070a7a2c62181c12700da0c0c57e4377886215ac7ed4303ab9a08262728704829f139458b41279706036e1c8806d01b608243e881270606170c5e08ad90eda18ac1f885d72966)) (q (ReplayFast.packedGroup 6 0x6740db84e509b60acc64741b7833a157c2eb85bf0bee22bc35490cb197a1f445c78383187106762af85d70b7e001c1f291d322f1028e87081610702028c2cf811d036e078a071c0e3085a038c33b855f224a01b46308bc116fe324c3e883c90152206c65440e3800e0674176867727464e8405e83dd082221743fd896301c62dfc0548c9285db157c2ea85bf2a3e001c0ce95fd1875028e87081610b51022e051808b01460bb418e83410f962d521a0c0a305da0c741a085430f961f1c628434185da2ac218ec0a31222449403683c305da028c33b85d5063a297459785c307c210ac3e38b6e863b175418e85c30a8642fc3e38bb2863b01b41e18a6707c21f1c55795e508550bb6176891101450bb605182ed068219dc2ea876f11621ff49ef87cb06390d0605187cb15220bb62df80a30cee17542af876f11621ff417693df078e4e7400394130f8e2cd45a0833d87be10aa176c6770ede22ec43082ed00da0f0c3138a6a85db19dc3b788bb10c20bb4046940b150d0bb633b876f117621840038a550c860f7ca058a6e8147028c17685c306b233b4892833d0bae0d045aa939b0733138461f43418bae170c1a0433d867a31521acc2ed01460d6433b951f16e2175c9d3939b102613848658cbd18250d6664b8b730baa13cc9cd434187ca04eca0b84e116bd0cf65b990bf176d0bb60518a5d15660bb46768a8d152e1384af2862885db028c55985d7000e29dc55582ed151a0fdc8928a670be2547c0fe8a83027a0b9c3b2823306810bb61ac80a385da0e6419e85d701464f7c3fe88b10ede33342b584930ced12f63be89a4892733b4621431d800e19dc18e8b36867b001c19e87fd11621dbc33b842d99da31821ccc2ed224a01b4083839907ca36c21ccc06d27be1ff442c83c70c4e2f0219ed3df19622d12176d51f05da0cf46768a90867b16fc55f85d7067a17ec45790cb0cee32f454342ed8be24384892806d05da165c2cc85d714c22a241cc8a6c85db4494036842d0786104442f88870b7e0bb454e442d87c20f9453643cf997a430c046439f86c6148a0ecc1d9150d0a061408a86867b157c33b42c1873e52ea140c2e706ca46aa0eccab5197a2afa0eacb2709b22c4206dc33d1979031645790cb197a27fa051d12500d9001e062800705ee028c03695d2818b0bdc051804101b601b400380c503aa076410d8dbf122907662ea85fb1176218435d8afc83ab1f2c00382f7014601b406d87d10a11031600382f7014601b456640078436001ca1f82f70436001c05180410a4e12fc27740ab98c252cc60740078436001c6df95e4800f001c17b80a30082086c2938dbf12f9001e0558007085a0bdc05180db07da01042ea8527050217ec09e88bb11ca218435d81d481571f2c003c42d05ee028c06d804105820f3c194800705ee028c020856501b60fb42ea80ab0d76215c86790cb03e614bc3888c7e81570bdc05180410436149c6df8916800f17542fd88bb10c21aec54885d50bf622ec43086bb11621ff41328a5903b202ac63083ed0502052c9e180c50f5e001c81f43cf85ee028c06d8041085a0b0410d8dbf097a0fb42ea82810bf6054445d88610d76303a160c42d05ee086c051804101b60f3c2d782eb1b86124c2af82c11561124e17b84928b5f0bdc051804109de157c10d8dbf0bf113be17b80a309271d2c06d442d85ee028c06d83ed043601042ea8527085a13bc472813d050207cc86788570f96124caec841089df0bdc051821b008213bc2d744939b7e124a2d7c42d0b5e2d64aec91ca8b5f0bac17b821b070e028c02083cf1b8616bc3b78b708b5f0fcc175863f115d10b617b80a301b6010410d842d09df36fc2d7442d87da1792003c75d000d0d1e46284ce85831dac79f41d583aa082e62b8151181d07562ec88af219e180416081f28147086c6df80a282ab000c943414f95e22cac65e8b1e81474494051821b02aa07540a7842d041619dc1a384d58ede2c621a3c3470f8e22ec43086f68417075421691250146086c0aa8957023e082c2578629165512be2708bb8885b44940518acc829f075489280a3043605544ab8347159a10b433b85d5095e1dbc0a785fc895f22ec430864308a70f7c578442da24a086c0aa811f01460d1c0ea8acd12ae082c66e86f710be221c42341d5a24a028c10d815509aa2bf2051c155043650fc0aa81d504361f441a3842d0cee028c3e38453097a0d0a229cc0f07d252cc0a88d8b18a910b60aa80a3085a086c08f862d10ae433c300813d116d10b610d852703aa05541a387d1085a0fc41f486aa885b086c0aa81d5287e1f4421680bd12ce07c2216c6e7068e0e1c1eb85390a8e53ea051c1d502aa086c2168677068e028c3e383e309de2d34a598151095e0a02051c1d5085a13bc3e380a2885b086c0aa8347169a086c0aa811f03aa13bc1c383470fa2082c21685d90e76570c2fe442d96aa2d1c5ad842d0ad62d42216c5e907d225142c085d90bf60a049e188671d4222bc45a813d00a2052405f87630ebe10b400e8879037a1a8c2258b5312ce01d45a884370909075610d815508a607541a390eb0b7a184425f83428c232dd45a6821b21d616f41f18151097e0a022f2c28102a22d3225ec55f0bf10d1e08f83d703920bac1fd83471a5d075622981d52b6e0f1466e92da83ab114c204821b02aa) (q (ReplayFast.packedGroup 6 0x54e05687d102a602b411183d3000e17d45fa8c9b09ca0f02111c15300b62c642ec8ab104464e6a0a9c0ad0fa2054c2b582c1015a0f4c0038be52b4e17d463e84e507510b0602d8153015a001c3e8856b0abe0b0433b8b070f96176463f83a50a862a721d2c5bf0bb22a6c28f93de858329cc5f18adf0bb2150a0a9c0ad0fa2054c1d285810bea31f427282c0874b054c2c085f509c20b062748fec82a7054c05687cb07a616fc02d80070cee1dbc45788b5219e432c43c83a50582371c3a583c5174631fc60c83f1196a3304ad386e50a6608544628f94878b02b400385f509c20f4c1e0d5a7075313a482642c1815a016c00385f5164e2c1c26f82c0874b19dc5738be509c23004601839d196a14cc90c42c187a6569c160825589d23e5a0a9c0ad0fa202b42df805b04aa0f240a987cb074a0ea42fd8a51115e22d443c8abb09ca2afc54e801d08960e721d4c5d7157d0e962df8107072e14f20a9c255015a1f2c33b85bf00b6001c29e876f115e22c445a90cf0ffa21e40a993df07e2219c65a8a9d15761314299839d80fa1a542444255873a001c056858107120e7c7e68f9904aa092412b8e811f5a3fe409c93d50c290e7e983929903810e7600386770baa4e7453d43978bb219bc2fd435987124f921a1cbc717f652cc601431d89d236ea117c6b7021d02b60568b59045e1704056805b15fa176426d85fd116a1fec6e58c42855717542ec8af8845f312c056c343063a0aac0568b610b82001c8e985d909a617f445d8861045d0d0e00380ad16850c760568b6a8557016c0568acc82831b3444d40ad8556050405642ab815a016c155808710be221c18e86310d3d048e2eb81228277115c28d40ad827602b419e805b162256dc642896d06850cf60908d230a6a484a09dc33d0282322419e813b078a17646968bac82770cf409d800721e62fbc1068c22867b016c09d839f0f8e0c7613f8b268277016c33b833d0c5a215c42f888702760e0c63b85fe8277001c02d80ad023619dc09d833d07c618b442b90cf03ea02f4300813d078a34840908bf1063a0e043199299042a0dbc4ca839d11850cf659583e50c86217c4438631162104ee33b805b078a04ec3168d2110be221c3b78c84827719dc08d813b12ae0f141f2862922f2136c503413b878a04ec58d431d984a0d045f842fd89aa2c7a160c21515cd09e635186d70fc223620add0f3177d04ee2df86770236157c8bc83e51655048e1f28cb6822b056c08a40ad80b6001c056813b0b86048c5638b53166e08462ec84db0421048e02d80ad02762bf42ec8122837b241441088b106b217ea09dca91015b016c00381bd0b860f1c05983a52c5a1ff442c88b10c4e02b413c8ac915862b0426d865f011a17f409d8ace84f3016c00387c7078102b602d81bd078e170c05983a52c5a1ff442c8627116202e4003831d011a02b419e83a9158204ee56285d52a6a19da056c5c32c5a1ff442c8819107202cc1e390bd19a204ec160839704f20bf477d80ad0f0e489a056c0ad16510f0605985c319a204ec1b78ae8875302cc565819d159e13941e385c30caa108c1ef8ac121e62b120dec05b017206f41e087c700b602e40de800707520f146908aa914c60ffa1e0c4c507820f1453192da8783001c1d4ca551b3a296a0deca49147e0e9426d8eed1de609fc3968a4e82cb0e040b281bc873f016c588439b80b62b321c1d0cf21960d6639a8cb486830d8c1cd433d95922b2c38b8ace815b02b41128642863b2b945618ae1015a290a187c3e115b10bb60038a7a85831aec56980ad15ad0ace02d8a508557016c0038ae685274f7c629422f86de4ef2045c3812b520fec31b80248097012c98188c880b7022c3e5805a8117016c3e38cdd01150866117905481174494348405b80b60a4c10c805b011619dc2f68163093247aca2282ab09c2136c4b390bb02762d72155ca630eb612f421e421980b60864149cced0ced086602d808b0cee1264a22821914c22db45ad84a116650866045805b0cee1564a228499157e086463084a11781086610c8c4c80b7016c045937d219207941d18f3307520e8409085cf061e002c021803708761e741154219a17e42f45d7940b0c95084632c85fc80b70844ae1805b0fa208642e18211000e2dfc5a1824316b1086652f821184221f4402d42118422086485d813b12cd08664b18211842217549cd8a9107ca190c42f88870bfe159454e42118baa4e6c55f405b811617d402d8cff0fa9016e2f885d5224a4384036805b038a084432f821916d22eac1608c208433170c2a1812f165908461088c9116fa136c9cd42118b8613942a185fd0cb22db20b9c7fd1291016e55d8abf224a01b42f890e102e6084402d8a5284230f241aa8a6a82e701b42ea8a5b14ca2a043698265079e08440b98a8a833b13942e1821881c70d943df408b81162444a0980e30cee1754adb87cb0f8e2dc46298c2b19360f7c21340e3a24a01b42df808b282624443e586770baa157c3e380e3033a2d646258c5f079202a440d419d800e474c67440e38b7e2e3c5988b9b177e0f2419e408ba24a022c07183d31245038e04580e3052619da071c0e3224a32745da806d000e547c0ce8b551696474c1cf419dab6e0f0462940e381c644940ce867701160a4e9d181630b02057c0dbc00d023a0aac149419daa3e) (ReplayFast.packedGroup 6 0x56600d80bb02b229ac05987d117350566024876d024f006c05d8cf7219e22bc6958a9d01661f44621402d8bb206f200dc2750036049c01681cf13ca2e8c2708958824f073c1418cff024e2eb44ae8b9a803700b400d800719ee208c867880f115e34ac1278567028a05645f2424f99ee433c4578d2b04ed016e0208c7e803702ec3e882750036016c1238a2480b70f641f685d90752027467b82470186016c41290cf108222bc6958c3d1a5a422c227838f049e0a92016c02d0ced09de0248a1a84eb02ec016867704ee1be43e88275176a049c060855f04122e6a13bc02d0cee56dc12383190e9509d6adb804117820104123844d0e95082e02085c30b7e2aca08dc01b024e278c32f89c08177046c05d8b26823709d4020802d023602ec1058b1307f22b6a105c20b2ba604ba105c01b024e273c56985c10cbe082c5208cff15a109d6020802d023602ec4ab8393115e432c1188d3f15b108c60208b2a8417010421481728297010465440c187e21ebc2ec81c70b7e157c276886727863a849458761017e09e205dc0bb039e2eb401686770c6222bc8678cb50c560fc42e081f1021a10f4336875b00361d74298853313ca071c2e085d90c6222bc1c187af2516123c8678cb5029652cc09e88b1111a02fc06081270cbe08245cd895514d62e3c67f837d06b62ed48af84370a1609ac17f8fc8841317041f885d9078645e20e7c041178105ce1e1842a8177091c02d868f191d016e1238c9300831f1c02d821b00821ec400384032852021c13492270dea0e1c3b987870f1e509c18582cf06a6238c0df408787aa0de40e782c105d64a1c8e082e880b7016c600805b010e199c05d808700821db42ea817300b64eec8798a430cd22b720b9c05b0176021c0adc0b314f504fe5f7945d14f502ee043805b0cce010402d80bb15ce00ac01440bb8eda1754020805b17de338c45790cf21e6371c5e3408780b61742020c01b00b601b402080bb0a9601243b680870baa574c0ea85fd117621842f7813f12d22bc205dc05b024e01041f085d9017634b467b80c3048e0e3c41290cf1082215c15282310f0a25a461140bb80b6049c1238bee810f01b457340418036016c03687cb2b9a2bf4020805b024e1f2c10482770e95010602d87cb00821db402489ea80b7006c3e3805b224a021a02dc05b0b861f2c05d81731472279421384e502b6250202dc0bb00b6272a0b9c0bb0f96283205dc7c7010e05cc105804927760f0c3b685d503d6016c13a827f01761284647427f80b601243b685d507864eec105827508560f845d68dab28b909d626282da8417016c531417380b61f2c02482750eda17545488c5f09ca17f445881731895021e3e3808682b717543b64087810e016c3e5827f00921db41e1805b0baa056c879845304160d040598a8682b7175402d830f02b6082a13fc42d1395082e5288655164d056e2ea83c300b634b433540878f8e021c3e5876d0555021e293805b0f96021c913877704ea2bf462f8c0f041619e2043c05b0f9609d42448c5e80b71f1c00d808702b609f402d89dd147209fc51240878f8e006c3b685d502b609f402d8a3909ca032c2fe88bb10c2021a0adc7c70f96056c024867482b7013c33b85d500b60f0c0ad8b2703aa574c211842b15b243cc229415b8baa016c1e183e3068234b40ad842b1a420a0c8798c2282b7056c61c405b8f96016c386827d8026012202dc05b0f961f1c62f405b8f96016c386409795fa28345cd83ff1885016e04b82f70f9601242c395cd0912489c13e90f30f0e016c8eb42ab8092283204bc7cb269600b41558097005a19dc3b783990bf9025e01688af219e1f1c3e5934b012e43ccaf18afc812f025c244cafd04122e6a1dac7fd076900b6016804f0091114e1f18452861f0f8c187442d941a02cc4eb4427941a277485f89e48627012400389f2836f1db402440f9915e34ac54e401381f2044437e81b70026085a07cc93106260eac1ec81e101f210520dbc5f1023a044437e83090cf9057e9d1815f02c606da1ffc07b13f50f2610a8eee878b508461d43c1a7164f7c5b943a98b9e30b21d2d0b9100d08b6169910881ef473498381e281df0f640e4828d01ee08b40f0861d01dd050605e814087230e8c59043578b3e079a199c01b14490c662af856518c5036e11980da86070f1c45d886126a90b161bc82c485eb0f0c98d42ed9a6226aa16dc42314d5038e17380e281b71d9406d42c186f20b6a135c55f04d50ace016839085374b94199428b8bb60c62111c4dd0cc90846340825882a7157414d40f780060a2a026c3fd0099032e1ab8258815b049c5c0404185ee010202dc0f705e9012e0c280ca8037061400d40498092054c056805b19fe012c111800714be2b341088b42844701245b5404b8b86170452d4049844601242ec8c772735012605687d1015a054c67f8a9d015a054c0038049009633fc2fa84c50751012e056815319fe0bb2024d1cd260e33d411382292532012402580090c324f3a111c0ad0fa2016c59380ad02a633fc02d83030446150c2ca80a5274e139440c88850d3a2c42111c0ad02a633fc159415382a62dc411187d10159088e0a98b7b02a6088c05687cb0bb216fc5bf84e5243217f445788b510f20e6c1608b608737433c65a844b0a66007433b42c189ca15ac1ce42238736))))) (q (q (q (ReplayFast.packedGroup 6 0x221c17d8a9c819701c40db80cb13f222ec430811507ca006208ac0cb039e01c2086c36f0b21032e00d804900e2000c228806d0702161c07e83e501960434169836f20a104360018aba81fb000c54840cb89ca45cc2ff40718082046c03880cb0eda19dc08a93a901662caa065c0411bc628f2038c11b0006114402081b713f201c445840bb808245c2036c0030082579403680cb0bae17ec45788b121961ff405d812327be0ada05dc003019601b45438ab1000657942eb85fb115e432c65e81b70175032e020811b025e032c08687fd11622592036c0032bca049c2eb85fb11621ff40a58f2501fa000caf2812702960f2c040806d0006579409385d70bf622c43fe82930297000c0938ab10296000caf285d70bf602ee459880f11621ff405d80fc8297000caf2814b078601b20a5c0490006006c4688a90824f010408d81270236006c065867702461764abd8230825f046c0208127836e056464e411b8006046a091c76d036e170c2fd88b10ffa3c949ef939d13b5047e1e1800302460dc425240cb8082378c0654115800601045498b5b273a006c0209125271104363b68003041601041e040cb82b228ba062c3d105a244ec060d333029d020600d88d1009100b60208c0280070104025800280571ebc0e383fb0b160b8c07b913b1f1e098c3ce885105f23f0a001c003043627cc016802b0182000c04040c1818200b401583e500062774321885f110e000c0158631144900b60018a0d0fa200b2060c01b02a200b2040c9ff079e0f32016c0031472000c015802d09ca0f342eb80cb018a17f2016c003019600ac10d802d141a00a40de8a38805b000c065802b0bae08442fe88af00360fec1bf802d0626032c10885fd116222641998a3913ba2004054841e805b00ac001801b04d20b441a6913b13ad00ae0208a3d000700b404080c10036012401581b72ba6000c06ac4af07ca10f43b28af08007035400d8049005609a41ec8ae70392000a06ac0c1036e006c024802b2ba60f3c578801b02a207541214003823e0de494380031151030600d8049005604bc57e4081805a006c024802b046100b60db802d0b820204a598c2301020fc401685c10036012413481c907f6030406a82d300ba44ec42b801917dd035601680810092006c1f885c1036e072464784e501aa00641808bee81ab215c42f83832b69030600d8049024e57340164081805a01042ac402d838e06dc2ea801b009209a41ec82a10082052c3d794b3005a223406086f905a6043408a816501aa0204ae085fd02aa1b34336875d017a02fc45782cb219e0e0c1d58cb50a6221ec35182790dae234c5e3896b023e0e1c8dc886b064217e421a86be82cb04340db814b2966136c6114155836e52cc2ea85fd115e0e0c1048c22822b0434024801b036e010449280aa821b012400d8151018306dc0a594b30baa030461c84e5243217f445788b5219e0e0c43c8cb50a660e7460c40c1821a052c02481c90036030408a83010915045600d83fb009209a402785f501aa570436680bd02aa0b3a060c14b021a006c1f881b70baa0a840b981150486136c0608c82821b06dc0a594b30092006c020810d1872139443680aa821b052c0db83f10baa006c0248269009e17d41fd8127137a17f40f8810d115e02f4366953102ab08ec11e831c8297006c02481b702ca052c0a88235291a371a0a8c3d9039208b20a5c1b702aa08d40a8865d09ca052a11ac041187505560b2801b00920f640e48041046a300c08f90f106f2055211ac04107c606dc2ea8173195108b667986e705a609a41fd87b3045a08f417982c7052d059600d804118c204be4928048824f0b442e9411580920f641d480af1996161c09085cf003609a41fd8115011621bc3ad8165087a53f41698cdc80db0dbc091405d85a60f9a00dc12700ba006c036812f0cbe2eb2097c12f00ba29aa097c041009604ba0dec5d707ca05ca097c05d003609f44f2412780822f0402ec0410096017205dc1030345017602e87d1017504164ee8697143502ee0828127017618ec35e410580ba006c1fb81270176175c2f887e729a2435400580bd020a0e243e8843b00ea33745318d3a820b006c02e83f70be207f409e80492a3e1db409380bb00da1f44af2812f0502056464d40fd837a272a02ec05d01fa02ec2eb812707de272c2e1895b282d03f6506805d824e017206cc16124d10176024876d01760fbc2eb87af003601b412383c305ea215c42c885f21961ff444387bd0f7618c436a8a63128245e4297852b0a522a9c0e28db1100e4ebc103810501fa027c06c80dd09221f7c11a805c848f02ec00d806d1522073e32f8c4a837b4f7c51641278036049c05d827d019604bc3e88a38824f006c13e80bb00da032c2eb8a0d144a136c4a040bb8082012c0208a3d003601b402080490eda02ec1e1862710be221c6958c7e817702ec00d806d0082547c344812682b30ed49ef412787120f1208dc041157d02ee0208c608037006c56c80bb0036046c5288b110942227208dc01b0cfe046c00d80bb00921db41f7812719fe574c5888afd09b610f4121876515ce331c578412780920f64027876d0082255c58c82fd162222bc26d90cb029e1f4457e824315ce047c697874104d610c4583411b8462006e00d8159024e010408d8bc0824f056412381270565) (ReplayFast.packedGroup 6 0x382060c06d000e16243e180d4800f03143d3806d011a1f242e6801700d20f6420a81b10182001c29f801910ae432c65e8c39183201f434a8e82818301b400b806901810316036808d0b12005c29380c5224a032c3e180d101aa038630d83cf187230645a68c2318561adc06bc4311fbd035630d8c430166312c62980bb057d032e090937d2192032a068c01700da4494060c08d0f92030463040cb91fe06ec9578182818b01b404687c90b12005c034912d000e03041e78c1918560dbc2b08fcc818330ec1068b2a800f01b400b8069011a1f246308c0f000e2bf205dcc430ac2314a059cc5f16b21adc62540a385c656145bf408d80da0e0400b858900aa02340518121225a0eec0e040a3802e01b41c0808d0b1217348be85e30a4e0284051408d91fe4c0478a811d02220232051c06d0b9a005c137838107f6162429381c9255e432493581c1023a076c8b787b325f102862f183fb0b9a07241ec8269053e1ecc1df80150476034427e81dd0a8d023601283a3238101b60018bfd00da1f4403683d3011a005c492806c811b569c0018b79042a329464584dd04a901b6001801700da1edc02087d5011a30d419d957c811b000c1f285db01460e04591815116f20dbc00c8857219e390405e8901000633d41148227260e4a6498192f1239a1864004822b1932035c50a859281030f94408406d8006005c0208ca72afa000c1e185dd21e60d0461a401780da4ddc00b8b8300da1f4c03687c926ee005c04087cf126e300c8ea8b4318020d545f7408180da005c040808d00da4ddc00b8ae717ae4754024408da6ee430404e8ae717de2f940618304810301b43e49377002e300a036c01700bb013c02dc00317f9013e00181ee805b0e849884017802e00b40279319093a1f245c78b9b079e2f02027c003177600b600b802d263212742c487c90f9e468c268805b126e013c2ed83cf18722d343538c22809f32a45bf8c3b192602a41b1804e80b7318462f85db11ee312c253801316b1013e35b84ca805b000c00b802d009e329ca8f83cf1869013e0018017005a322c3e38003282630d41b191f3027a0f841e18ca509ba103442b885d10961fb4452875b228a1b34356801316f100b6001802d18b6329c67f87d1193232940098b790426322a016c003223d005e00b87cf000600b45dd404b87c24fac79f402d805a1f3c00b402d800600b41f08b231e7e433c42b8018802f000c01683c30a4e0c3c0258bbb15b217741068b8f009e2f0420885890702215c00b90cb070623149ab839b1fcd013e001804b0f922eea025c02d061e0f0c02585db1a5a2c9c369804f0f79012e01683c30096016c3e48b2a80b700b41e18048809f243443082f48097000c59180498bba34b2016c0490fa201243e98003009233fc01685db0f5e322c6528b23177632642e286d309ba071c1f880c309da4d9c148910b120a242442287fb1082125c07082530551012602480030f9e316a024c02d00822bf45cd8c4b18be030c024912d26fa186c16f941d16b21adc796404998be1b4c0618c4b0b9a314c62187c3086215842c4917d0d0e3cda020c00318b500b600180290f961f4c65340298006009e62d801b8f923182003c3651b71000e00d9125005a00a4003821b00361b0c0db80030b86010416980270092035457e40498052001ca20801a804f00a410d81b7000e006c36194b3004e02cc607402785a601741de82c4800700b4001804114a200a410d81b72966001c00d82d30006009c02e8a86808300a4003821b00361b0c05d402d823600a410d800700361b0c0208b2b01663182014c04b005200b400d80490c060124016804b0006006c5eb815b29462b9a016c04b0036016c2e1802d009e175c60084e50a862d0c436806c805b016c025802d180206745eb406da24a2b9a02dc04b000629ea027c02d0097012c027805b00da175c00d80810eda19dc04681050ada21ca046c5c3011a3c943fe88b10bfa1394050408d93ba150c51c40818ace168a036c04f0096000c42a89ca80b7013c02580411725013e024804f071203e2027c04b009e01b402d40719852502c58b406d836e159400d8c43079e02cc60c940b160d016e02581b70aca016a027c04b036e15940018a9c8097012c02780710bae01b42e185fb11621ff479285d70b8617ec45790cb13fe4e7465e876d13b901b6038806d0096013c001801b13962a1c0ff8677010217fc00784c48103000c2bc836707d6175c45788b3219e432c4078d7b0f7629443ad8a9d0ae2561a038c04b009e046c2e1801b008228f461d817b21fe04f41008b2a809f006c0208049036e013c134807113f222bc8658081011a0fd4062408d836e01c44fc88af2196020465e8c0f07ca0c0a040c071036e27e445790cb219e0124027801b0082020416883d11876371c060408180e206dc4fc88bb10c20104630808d187501c608d807100920f4400d82d107ea06dc99980ca80e3046c0db800315220f3c543404b80e2020402580fd0b86175c2fd88b10ffa3c941bf801b273a441c4ee40fd8102012c00d83cb0b86010451e8de301fe19dc1cb957b1655012e04080030082012c4e540f9a20e006a040c08100e1032e00d82690006294489d80f880e301c406580fd021a170c2eb85fb11621ff47928a0c81fb032c038800301fa047c31d89af10be)) (q (ReplayFast.packedGroup 6 0x2a42002cc430006316c2f08afd00aa02cc07e801b1522009c0028a0d00f618343058c4b0b92029c2cd8c53095232e47268753027a03bc0bc400595fa009c07e80030166006c0158c6107e2177c5488c4b014e316c2bf8c5f09a203e49b387bb000a04f40f98821104a1ff43fd8949203a2f5c07d8387038201d4073400580061d6c36786d107e2177c62580a70b92316c2bf81850bc2149c4ba94df23d615542258c5309d610c40848bd71292041c4098819102e433c43c8885111e32d40fa810b0a1e014435a86fb0e620014243888b029201dc2da41098eb619441c382ed181e3f1c1978f6c81f3241448587fd104e252480e8cb506ee2f5a013cafd01fa317c5cd80030d1e009a00dc00318b6006c0018c5b020a283403d80b307b2317c3478b9b04d2312c07c860d0212314c14d8d1a8213134443487f501cd03e60018ceb18b502ce0018c5b09ce000c62d80f918a604245488105141a01ec2f085cb0aee12a430d80b31d0904265ac81d1014a03f405c861b01663be207ec00309ce316a07cc00318b603e450681051522139c07e41058b9a43ac00b40fd98be2d642e3938b014a20644428c4b0166042a07cc0f91522166c62540f9800615bc27f8c5b1006312a077c00318b61f241808c6117ae555465a40e18b92029c66740bb800602ec629843118b601f40188c5f000e2a440538c4309ae314c21884e71fb2110c972803d1ca9035e0018c5b26322bf48678267017a32d409e85e32196177c1f887af038e15ec3de87bb18ae1b343ad853122061674246834681ab019422c40d180062eea062c003194e000c3478b228147000c652408b8b9a357a035c003163a2c94a528ad4806b0c5c01a8000802f001c33b81c9002e173c010942c805b001c33b93a3005a4e8200bc01d000e19dc2c0801700d6010200bc01d002e00ae3e48040802f005c00e87d50f86186c6258c530166035c621401d803a001c33b8581067a1f0c0af87cf002e00ac30d8b1116322c9c58387f701ad00ae00e87cf002e1f0c0158b7116d62d8421882e31f6900ae00e862d10b2220c3e7801700562fd45f28bef0d8a514a015c0070cee160400e85cd0c5a215c86787c90f9e216444180a304ce02fc65a8051002e474c1f181c70f5e081c86593670f864c94268802b0116326c63e8c8f187202a408786a10211022e0628c85185631bc05486b706c6022a062c62d10ae432c9b386cf219e099c05f8cb500a2216444181091832308c3f494528057001c33b801d0b9a18b442b83e30f9e005c8e98d610056194a051cc93195231fc64e80a9045d007600180070cee160400b805902be00749bd93ed01a1007600b80070cee000cad887d50b02032c051801d10ae433c04d82670142035439680c481ab0e0439682ac81a301b459180030822215c41f8bbb1a5a030c132859723920cc436685071869008631080208197000c59140c58b02144a051c0030c862de200ec5e910ae433c865809b003a33049b3826719ce15240a0409b8006329a045c41310ba1fec3f680e70e0e11e42408fda80db000c5bc406788fa054c033831f08e6425a033c47f0c5d01660018b3e802f004c3e980070cee004c4928d950b020e2449a87d111f20f640e48017083203bc02a84e900ce44442d0859f00da059c02c835880db18f431a83bf053a154439b94070f59019e2c08066802f004c00386770b020e243e888f907b213ec1d684e9002e019e49a80af042e0574ac8897a802f4cc4952401387b2001c33b81c90b0224c40098269002e022c2f085cd264a0a7c86087c909a200540b3809d0f9e0154125806d13460f7403387910d9a1bb415d81bf00ea1e343ad809b0f72541c484409b995231fc34a8fbc8117004c003867701161dd4498858119e61e44003867702ba24d40df830b004a019442987268117001c33b8013126201b66798d2502ba22240124017926216041ec877d02d2022c4da80af03cd004e009801680d717843a74017800e19dc00b877d0eea101c035835112620f642c081c900da026c3c89590813756748bd80c480db001c33b80170efa24c42c083d90482057404d923100da10540dc85a110160212036c06d036255e204dc931000e19dc120815d002e01ac3c6877d07b216040dd81bf00da01948cc880b013616841a281e70512187a035c0070cee005c3ba83d903921f5414f80150c2646f4033c1670b0217a422b880b0f2216c4ac884ce802f24c400386770b020f640e487f1002e5674033806b0b0a07848bd85a5136a05a40d380cb0f8e101c05140cb800e19dc3f880170bd2160403385850b4215444da84b507b207840d28b08802f001c33b89310b020f64120815d29be4e444da841508ae005a062d1b7132218d2060c00318f1028e1df87370f5a229ca0c406b82ce01aca6f40a18006030c5dd409b8e4e1c64a3d408d80065512036c3d90392047408880170b6e18d200bc11d0222026a003c00726ee013a003c06d0fa601b42c485cd267a001c04680a100da005c3e4852718062d0c8928ae70c5a1e2c1a140a180da005c034800715ce149c89687c90b1217348be834300aa0282046cbd7000f01b43e9806d0b12173499e808d00da16242e68017018a1e74003826f05c6028c09081e526fa14841d090c9008646cc42140a380da173400380f7011a1f2405180c10f86) (q (ReplayFast.packedGroup 6 0xac401f81e71e021c4ca654125812e013c04a8617242e1f740c841198182049408c80470072053c03381390619053e08c8039008e04940a7815101a6004433092ea82a31e343d380d30022025c2ab817500fa076c75e8ec108ba3aea0a7c1250232011c01c85ed029e55dc18686990d3609c419590b10e5605b20a7c1190072049409c807d029e3b5c26b8182829f046401c8125008e025c09c8067007e02540a7846f051e395438f8edb03e6127c2b78154829f046402380391cf504e62f684b521a904ae1c581db0d5d049608c80470072034c00880970bda07cc9d481fd0a8a030403d88c90f56076c73c4119812e013c04a95670991025606985790bda04ac08c83090b9e025466a40d381a6060a08dc1010235035e05380a914bd034e06b80970bda01749d481f302ba05ec05183cb1292029c40c87fd0ff6216406985b90081035e027805b012e07cc0bd85c901ae4ea40ae884900d9035e9d480d70082528c04b82d702ba0344060808906463dfa06bc09703e644949d481bd05e205ea067c5030411032662380a7151902b61e380ac812f4e8c04b81630b0206fc0dd80c9087e033c092815f027102b640a8626812f33b4a22836107020e1c0b185ed0f2247ac2c089b51b42057c692834b167a4e841ee8557274612d41a480970082053c0a88159045e08cc05640978702025c0b980d7046608be7d68fab08de3e9a0a7c3b902a2056400c814f00fa217411988331f5a3eac23d825e82b307c406b83b902b105460b9816907720542116ccbd0da6237a115c1a70fa908a61b7811c844f01fc34a826084471684959421b8a2e163a109c36913ee27aa0ccc3a128c105de0bb89a70c12126a0cac1951f3e19147c941958c92191c7f04191919203020c5c0f102862c320c3c1991ee505fe2f5817f030e06547b9417f9d02062c7344177934e05dc239845b1da505de7668467212105c61ef9482826f13c427c813682db05b47558eb082db1ae423b846b20b505ae5b2810103e503ce0798a5f07ca055c5b540f396ea01b49bb89dd0bb60f94684808b16e203ec276856305162d342f98acd028a0dd437740d387be0dac206404581a20b44036804f05aa0114168805b042a077430d8f9c808b106c16a82d103ba0b44027935f25324c0c7428fd104b64002017cf431cf24e0c9a240158f9a026a008c01500221b2424e80d301a1005600886c919da07cc1fb85ed03fa1dfc9d4849d054203240b680ed005e0054023804501e608fc20d80791d1a518c3cc87a502ee0542079c3f7002217b40fe898b0d9205b4076849d05324b3439084e8805f0fdc00886c902da00bc076c039006e4d1a017c02f0fa2127406ec1dd2a5500be008802f07a61b241fb80c9054217b40fe841b047e0b74ad387291d1900be00886c907ee05b432791e1005e0e141a6402f80221b2406483f70bda534421c816d19da07cc20d951b0f360602008c677000e00bcac591e501da03741e985f10f0200440f040ed805e19dc00383f707a603b46f280b106ae07f2076c677000e00bcac591e507a60054076801104260d5a00ac015268d03760178677000e0fdc1e98de51606247c0fe402f87ee4a5433b800702d605c446b8677000e05ac0b881f3093a00bc9a3821723c20dfc3e881dd0c363f4474281931e9d00be1bf87d107a60fdc20e850503ce16940b8831b0cee001c0e480dd242e06448dd804501e60a1c0178f9081e7141424e816b02e219dc003921701e60c6c0bf419183ce16940b8816b0c9e06420bfc1f300f2013c44f8e7903be0dcc08f40dd81e614140b5849d0c36077477c8ff101ba3a1401c830881e70f4c07987d101a60b7489740f38a0a05c40b583d301e61cb439087ee81e71274274401187ee545400881fc802b02bc1fb80b1099219dc0038ba10ee2167c1ed94d102fe03cc142828902d609a433b8007069a00543d3914b27063a3a079c3f707a6072410d951503fa03cc00883bf0b4a2e8210dc3f707a6167c2d683b31741084e1fb94d3042d08461fe83db2529083605385c909ba0e92105cd8f0305065e0cb81b6841311d48878862840f3fe42968fe88007000c9f641ff80062ab20fac0030a8107ce001825883e3000c31141ef800627520f2c0032b310776001956283b7000c8b341d5800654820e7c00326a5071e001945a837b000c97141b78006352a0d3c003224106760018ad48307000c645417b80062ada0bcc003171905ce0018a8482d3000c5e241678006305a0b2c003181905760018c3482b7000c61b4159800631b20aac0031901054e0018a2882a3000c613414f80062ec20a5c003193105060018a4c825f000c587412780062bba091c00315c504860018a0a823f000c5f5411d800627c208dc00317e504560018bf88223000c5e9410f80062ffa086c00313f9042e00189c88213000c51b40fd80062d9a07cc003151d03be0018ab881af000c54c40bb80062a8a059c00314f102ae0018ba8812f000c534407780062e5a028c00318b900c60018b248057000c646402780062ef2010c00318f5006e0109528800b000c57e8c5b09a2001462b8c4309ce312c62f801b005631840558027141a001c54885c9014e01f407387f50ff21ffc06b88770175009e2b4807b11fa20943fd88790fda1a5401880e7093e1c1a00dcafd0bba2e6c1118097000e) (ReplayFast.packedGroup 6 0x99a010c3e3130221743fd8857219e030c950802100f6039426b802a812b016404a408187c602040f980e902ae2a72040c0c101021f2463f4081830a13741f1868f0176055c5d18c19153a178c0408be51302111c42b885d0cee1fec3708b610afa04c46734081839205bc1bd83010102036a074c40901c7041406ec04f002d004e9bb801281b71f240798b6281af11149a484428063013c06d80dd0f96035c022841b05ae0b440518031024e1a3c0ad403181c6048c018836528421b4c7e940e38466030c34780e32845035e3e5809b01ba035c06d804f07ea032c134815d07a252cc2ef805b0d1a19dc1b282e7114216041a285e90eb1035e06e87cb01b61f4405180d7024e056c347817881af034402780db01ba1f2c3e880a3071208cc074803101ae1b4c9a08fc081d308cc061868f284a038e1b2810e81bb1f2c06e40e18d1e026a06ec0db07a24a3416b80a3018a011206dd51f009e1a1416b87cb01460114676867701b607c408780dd02d1036e1fb85f103fa04f4892951f19da19dc1e887d10f964ccc051804501b60d940b3815b0d2a038206dc0e30d2a059c06d802081c70754070815b03ea0084173833700fa207442740e18da6038ca5290cd02cd037627186950459035e0918365071240aa040c4090df20202069c1851e2e3c7478c8f1f0362033c78740bb8bbe083a00ec01d02220f1c059401d87860f2c07c400f801e0424051815d009e016c3e88041003a0f0c0b8817b10b21ff4a2e8182815302e4776804d81ae013407e400f8152003c0ae80410196013c02d80bb014901de03b81828177028c05d87c7013502ee3b286dc816f006c06540a9801e028c3e6809b02ba032c027805b1bb2029600d82e4802b006c08a400f8146025400a815d009e016c1b3814307d2177c6dc82e5014a01e40cd8103001e052a052c15d02860fa4027805b05ce0d9ca4e8823109a071c19b409581460574020804f00b60f0c3e386c1013500be1b98079005d024e0c580f1183d0236020809505ca0dd404680cb025a0f0c02e408d811a024c9dd87d4811b0254172804101460dd40c280d107c20294065809305c201e43ea804f0826016c42e885b03060bc43fd880f00ee13740bd808d017a039c0a5833f013a0334153838b1e01029602083e1012a0b9449d90cf10ae366a04ac09500fe030204aca3101a2006c065818505c2030c6be8e76812701b402080a306ea104c027885d00b620cc10a8227018101de03c804f00b60f0c070817b00ee366c42b885d10b61fec40780df003619dc046814b012602a40364093a9460344066815d028e0e32046c1030ac6068a03bc04f00b60dc405184dd1e61016602080590f8e026c1f2804f00b6018c084801910b6203c1b883c3025a19dc007814b01d20302031c04f00b60164020806305a60e0427a40638082013c00b817b00da0294036805b07020dbc1e44059a1e61f52026c0a9014a02ea01fc42f008e434a00dd125003500961b5837102d1006e03187c7012e034c008804f0bda07cc03b801b0b9e030402c8025098607ec04b80630036013c069801103e61f1c2e780c100b20f6401f8782804b034c1ec809703e601ec2d08063007e00442f68783029e19342ad87970efa4dd404481db1d361c640d6401b80c601dc04b81f30f8e00fc0698011009e17b40e5801b018201641ec809303d20134221898b015e023404a86b30b76009427b845706561a6c06e40958b6212ec256814f011205da046c0d3007e0f640f483b10b6e025203bc09703e6018c3e3803f01a6004402785ed039601dc04685b3076216dc060912b012a006c02c4095807e034c2f680931316073418a4077809e016c06985cf0022018c3e3809703e6030403b805106e202540a5407781a600440204051816e01dc1f7805080b3010402c80b787ca0f84013408d807e034c0468125016e078a02cc05b00820dc402c8103029502de0e585ed0b76125405b8043012e4744069803f025615340ba81f30022435426081370aa206040608795119104de06088c90f56076ca8e412b8bda034c01f86fe816f00fc06980b7056207a41d183a126e20c52092c03f03da034a06ec0890255023601f80d30b6213e404680dd07b2024c0f48309059a085a06ec4d1012e07cc02780d30022018c3e380c100f6010409280e5017a395c29d854901b904963fd885d01360f9408cc98100b5037604b81f301a6004401f8457096a07e41d081e911560b64122408d81a6004404b84f90b6200fc94194c1061214ec2a4808d01270f64ab2408d83e60b64044824480c7034c008804f012e1f543d880410eea08749bd80630d9a024c3d481f3011a0f84068408d80b6260442b883f01a20d7c046409381a600443ea873f01250236060805b0296023404ac3c3020615bc3a4409381a600443ea937b009e00fc10e8775105216ac2f685510b42024c1ec82df01b9024e0ba8405039613340f4898b012500fe08c83fd01a600440278097071600fa02cc04100b2102c42d880f1312052a01fc11908020ff401f8097009e025430b921701a600440ed912303e6030403d81c71d3900fe08c840501a600443ea8125012e013c08c83a101a617b409c81f7029e168409b803f03cd053e32687930ab504e60698119012e013c04a8617242e04941fe80110716076c1d0956724ba)))) (q (q (ReplayFast.packedGroup 6 0x2c4057c0af042102560f9807723a2077a046c375012901de03b90c10bce173466a80f700be07cc008808d00fe39dc16c82b50385023617181de80ef0044046801103e601dc1ec858503c2167c02080fb224a006c33b87c700a2046442d880f026204f40a381fd07fa057203bc0112b4200440f9807b1f660e2c1fe85f121aa02f403b405f80be018429288ab11fd017e2f3926703fa017c1d094cc81ff03fc0bd41ed82da059c0a98e771f7a31cc7da417f82fe062c64741e98962394a0f3c1691d021bcc0ac8fe682d305a40f2c1a302da3f5a0f1cfcd1cf2068c7e341df80fe39da0edc60b0e45036606c860d01a5075673d81751d0505de0ed81d502ee05d476141dba0fe3afc0cd908883ab3aec09c9082839b3e2c0bb8f86838f03a47ec41c5801211620dac0f123ce06d20decd931b0a068c07e41b5836a06f40b3816f1dbd06f676a814f214900ce2f088a100661b6a0dacee1215e05b485341ad8f4e019a096c12d1cfd059674081671cf903f674181ad1d0103262cf85a10afa492a04fc60b0192027a06cc16501b23f740a88fe881b305d40b18fd6809301040bd83c70eee03e4001804f0cee018c02d82f50092215c065883f11c2451406c80bd2a9d000e879804f01fa000c02093a90cee47cc209885b101e04f40d0810881ff03fc02e40038082013c00e8003081e215c86780f90196034408495af05c906860b9807f034102de084805b029605740bd8367079624a499a82e5102603e4867809b293a02da0b2cfe51fb205547f741118fa60422059ca3d0f920422052c0b3014a05540c8906680ef01dc0204025804a05941b38110818f031c3cf83070f0106c63d491a2812b084c4fb8094829b12d40a641ad832239ea0cad3d701a5063e38d93d682d339f40a98e7a829b228425982c8829303e43ea41418246371c0b44007800e19da096cfef03363f62087d249021d047e06980471271043e462835a813f3f7404f8ff8820b160c2e584f121a6147432d879d0209043673c8fcd031e3daa082c4450a320edc08a408787f6021a077c0f90135007e7c8930d239d00561c48105002a06ac0da87a7003e179c93381fd00be40f4a1a83a1075a100401e803705c2034c04b84b5052a11649e4810c803f007c01e8443002a06ac0da81b10ce64984077401f836a06c400f879d0a41007e0da801f03621e7458c83110945015e52581571615007e02b801f24c206ac0da80ef8cee1e4401a401f803e015c0d581b521ca1e540d4401f80ae06ac0da80d306ba000433b80ef003e14bc0c88f6c81a7043c7f48ff902a63f72064c0c902ea06447f640c99fb604dc7ec409f82423fba02bc0150356178402b85a10a21015e0da81ab002a146c0328085006e57140d880d7070222843398527020a027c1b0917d09a212d425987910f4e1e740698001032a030c06483e300ae323c2868aba80af104c42e87ed0216047c7ba8faf200a400c35080568193317c0858f4d1ff23bdc15e80c8823f042c38340d7807a035a087c10f02ce06447eb410f9fce05547ed41058f9e0052077cff90a5e3dd205fc03d0886172c13d40b3a0c241a40a99070814b417c0b3905a813f041400a408f840e3dd2031c06301a1007e46295c5049900561c083890082007c00a815c803f013c096401588120d8400a81e5003e013c209801d10ae03e486786771b8e05040478122802b06ac8f9840906c2013c00e809f038a023c08785230029027e02780b301de0f3c052401f881206ac0da836100ea07940278413003a215c42e90cf219620cc04f80b301de05041e78421196a177c6608d5326ce19dc19a8149029a1d6c3af8763017a02fc36686a52722097400f82cd0a72497c7d3409f809e0f7c0ab811f011f0d84209885d10661fec42b83df035606c403a82e70772003c3d3879d0f2200040de8335035a353c04f8851011e037a0dec36100ea042c12f41ad840a0cd411b8f391eee3dd448d87310c7223ac3a241a9806a19da040c4850101068e23b8080833711e4040419188ea020203ec07d0101062e26b808082ff138c040417788e602020bac471010105ce2b4808082e31584040416f88da02020b6c46b0101059e234808082c71194040415f88c602020acc4610101055622f808082a71174040415188b602020a7c481010104e623f8080826f11ec040410785d6041a098c375253d04b62048016825706a410d412785ee0862092c5cd11fe00e445c40eb81d61b1a090c46f010103e63e480f8823b029c0c140f98f961f1c051937b010213a427189ec804b009407c408d811a042208dc56f010100d601a86e2822b07040c081f2814306e4050406780ce0202086c1df191e3efc7de87011f71042e34a808080db026c020806d03060f94139410786f6396a03fc07f010103f603d8229024103e60868363023903ce0bb808081e30c3404040e988620202072c04f00b608541b98109006201b2060c6f9001d021ea148086810303043e98c4301821f2463f808118fa1f3c060408198ce03940408b0681cb1be41f280c10812039454e815718cd039608281f3011201e473b806985c201a417140db8b1a1092050c17f03e502561b68bc280f70dd41b98110804f009c085811d020e054a013c1ff023602ca010c02108121be404a402180ba0f8c4c08857219e1f1c01080270142) (q (ReplayFast.packedGroup 6 0xb40444033800600449f480328023007c044400382fe000c00d80590f4a576c096400380220454984800327ae019a001c011022a4c2403980550056078c001803f03d206fc0f980491aa100fe6c28cb90346364a008c7a70022019c01395da80231e44000879d0f4e01cc02a802b007e011c98480fd00c6053c0cd801080c73fe40d18fdc807f1ac407881b52bb600fc33b80511ff214ac7f4405182ca053c0b78fe6808f02840f48e53037a028caed403380664f84045403b80ba012c2544033808e02c2013c04b00c500660368019010a00ec028807d004e00cc00a804502fe1402036c06d00a2018403280399336034a00cc06d002a01440c28085006e00ec01c81bb013e02cc7af8f5d1ec6153c00c81911ec902ce29380b31f8e033c7e640b38166153c3c6908481673f3c7e480198a92006204fc051002a021401c81bb006e009c01d809f0a9222842a781b30033017433d8019003a1c740578031074e35dc3bd82e2813f00ec7ca8027013e18541248fa8813f0054028811e80db0174028806d064a497a036c051007a00543ee92ac808f01b409b804680db01b40af8121212101b684a81532141011e058816703224232016c069005a011c028807d00ba063c03381a51f4a154a016c04527ae01a40368051016600b404f40b380d2576c02881ad0381011e0238448816302c4849908f02c6425a058c0b1213e055485440b182a205d4851400383ce000a057c1db000500ce01980028157032400140a981b2000a04fc09f0005028e08280028137035c0014095817e000a046c1250005022e8d78002807f00fc001407d8446000a03dc7c3000501de661800280db4c94001406b91f6000a034d1db0005018e8be800280bf4464001405d8bc2000a02dc577000501662c1800280a315fc001404f8afa000a026c5e30005012e2e58002808b1f3c00140418f92000a018c7d3000500be30780028057182c00140258c0e000a010c5cd0005007e2c48002803b139c001401b8c1a000a00cc4ab2421005e7e68f6b0a5a3f22009c4b122d900463798002801705a47408fe702b23f6a001c0110fa2000a004c00b001200dc157400f91423592001c04100221be4007804f0026005c00e8003003e19dc02d80cb00c60dbc025401386520044084802100550046008810900261f2c00c801b0832011401292950195009607080a28037004c00c8389003644bc0128390803700bc00c80130712004c018805d05ee057400d8ce5206a3e3a017c013071200963c780250025006600983890062017430d81dd003205ec028807d1d6a03b40d281268033004c01881dd0c36074402680b900323c1200dc0130062006400d40258062017417b839f1f1e006e0728fb2802708ac20487d5005e000c0ae8409029200443ea87b70166001c0bd83df02ae060a008c01103d60162008c01100820174009802b00221f5400d867728ca1b72009c01b0cee013c00880250826216c40781a1003619dc0a3813d0146013c00880250826215c8658013005e01aa009c41310ae432c00d867723e6004a015c02b019500960c2802506e2000c0914059802200bc02c4013800607ac051815b294a080400940598faa00463e5801100ba006c33b809b01963764015c00302b90046027801101fe006c33b8185014607ac0a287cb00da3da40758f408023006c0c2801100a2017c0f7817d1ed1006e00d80cb0292016407c806907e60dfc015406d81c20112015c05d02f600ac022841d07a202a2015c1eb01460a84061820d005501a60a4805f80a210ca02cc0ef0292013c0c2805902f6017405b83cb0af221a4409839503050166051868f008a06141e9807d01a20fd427d8e77299a181409d40518fa61f4402280a30f960044062404980ea04340c68186805704bc015868f015500be017804f002e042407c86770082032c223805a805f013c00e804902f603e433b81a7039e104442b90cf0282032c1a7815c805b195c4154027804e145200fc0f90faa377c00f4027802a337c2c0845726de4f5200cc0450fa249ea009c19d02f2000e00187cb0006004c02440038006013c02d837f0022547c08880ff005d000e001801903e6004c036817a8007010400183390cee00640f9800307fa17c4066817b01fe01740fe820b06e204f440b880f03410066a0580030672001c0bd811d00a2000c0278339000e00740bd816100b6010400c885910ba1ff43fd81d301f618cc03a959701bd000e009951f004e00b400187d4804f547c00d804f0022009c0888677029600440bd805d07964cd42b182b8805b1f4400fc04f00b6010402c81090296030400f8371020600b40bd93df2752205c33b880f0ac6548a02cc6f9001e013c0a5805b0f8e0164027801702f601441dc804080b3502c00f402d8026007e027801f0196052c02d817b0f8e1be404d93df1026433c950800f00b2034200fc041002e032c01081088027004400f805f00261734016405f803e004406e401f80ee013c0f9801f00be077a00fc069003e139c0d8401f80ee0f5c980808b022e004409485f300d2031c16c828d00be007a03bc1f300ee01fc03d4069802201a203dc05f002239dc03d84c70f9e0b8a03dc38b011a39e203bc1f3002201ec03b838b1f660304ac6407780ee025400880b1015e5682058c0110162568204ac077012a) (ReplayFast.packedGroup 6 0x4600a8a50801b003c09e83e50f6e0f1c0ab883510ae433c012400b94a2004c65a83c32bb2433c53d885721e212da004c0970cee176ca8f80970f6e000c025802103b22a1c55889070eca0f3c27687eb14f60e1c00b813d02e214da001c011000e010401880010012000c005800d003b313c00dc157157d0036022804d001201040088031000e0004001800b05de0054528802f14d62aec369801b03e6003403f801d06d62a1c3d083fd0a4a435425c8e86803b01fc73c8525004d006e02280090062001c00080110006010400582ef157629ac00a8a5102fe025ca8f8677150e042c1164015808a29ac3478aba801701340178a9118c2002c0f580048017011462f804d008a05fc02a802f15fa2e6c0e586d307de006c86594a50f7219dc3ad8097185e007c00680150266485c3ee800a8037029c3fa881301ce407403a801a80070134000802f0062449400291250082000c00e82ef16550076a2e87fd10b2008a001d125000e01040008a51000607cc55f807f00aa02ec54383fb003a0f0caec8a7b21e2022465c401d802657c409e814510ae1b2c33b944d01320bac09a400380822afc0268045000e005c09e817f00aa0004001802f008232d44108825219e209c3fe87fb10ae242c3168a5f00260f0c09f8d31010e0bb455881d9003a03a404e8d851fb6039c25881e4802732d486788572be100460188c4b0012001c0208327002244940248857219e004c00b813d004b2c4465a8c92803b0f5413480171e2a0a7410f92ad00a2044c037800a8027001ca3f81f2802300245d682a10002001c0208031002603ec08a801d010a004200ec001000e010400980fb0019004e6498aa7008a323c0188c4b078e036c056400d81120452004c03301120024006803303e619dc0b9807f00023a02006c03300aa072402d8069001a009400f84ab0f1a00ea004c033003a01ec000801300122f7c04180610071004e0268001005e00cc0f9807f00f601540e480070302002c73c80131aa1007633b8033000200740f94015896a005201ec04500e1007e00f880c801b017403440098012003201bc03118a5005e0008016806700c4071402d80f2011a00bc017037d00760c2817300fe0224740401b81f6045200cc0bb1939001e0198001000e1e9c01d4007800e1e9c00c8001011200fa00cc0010f4e00b400380890cee23140f9914902e640a200ac1cb00324972003c02d002a001c3d38001003602d422c8619241200fa00dc01b005a00541c383810f4e000401f90f7096600c425a801d118a00dc0a682e3014606648f38073038900de01882e11d1d006e3d3802d0066000400d806680670054044402d805a01143c880310f4e00040158055089600cc22a84b5096600fc01b915d03d20ebc0518d76806f2034031403580860242016c44b006601140bf87a700023fbc7f6814f1cfd007e02584b100ed0036006803701190066037802c8023022c00a801f00a2000400c801120d641b402c8167007a1114832861901a9004601a80510002004201ac01f0002029425984b50032000400f80a501aa198c462835d0cee01440c28017035601f402982c3006a06440324053a0c241dc79590792066414c83a832d040a014c1518239105a20bc46a806c80fb0114039406d8c821a84435875d0db1019683082512059006600f80510002006404d844b0149007e00080650cee007c00c406598e600047dd852721ca019482d852b0f1a418a032c52721ca054c7db4059a0d64174836904f032e3d5a028c1a5002d00d68259053036e3d52007c017008a00040df81b900a2042c20b800f0cee01643ca8d11006901666b288c5011d003e00b8001037e0e04036800f0a35014600b8001037e1e9c01f404f808a2aea024c2250821011e26e80a72a02407200bc001002e019400a8574802f005c3c680010aae06a200bc00101522cf42219149136219dc0479263002a095c00b403b80a23a0c7fc816d1fd1009e921810c804b016c01d401f83da3eea00dc027088100460e0803d255900063d4809f0062013c00f805903e602bc03e80110036009402380932492019408788f5009206247a28001065e0dd407a409382ee06340ea8e7e8037006c3c780450f4a024c03e809f003e07cc0088177031a05fc73f4093809e02bc462807d06b60154008801f03e6027c02c80b10142024a058c0d50c4a01340e581fb0982120c94940a18cee051458c818b038d01f6057801b228601f2023c04f015e23143c9835b22a2439400f81f30062016401080250266080c0508d4080231e9404f80110036011a057c01b003e022404f87a501e502860c5819e813f006c022804f0cee027c3d2878f00fa0004050853302fe3f92050cf6f1eea058c7b8409f809e0164220407d803e016404f80a1015e48e43d4804503e605fc03e8e7e815f23a409581af07ae041a051c2e30ae60b82050c04f013e016400f8de50885027e8ca812d011701140bf4085808a0b82023c047039a066c09c8f8480fb3d240c98fca80db007c3d381be80c71f74050405d80ba13c4057403f81fa00fc0cd814f1fb501267e58fcf02ea3f1a023ce6f1cda05d47384003808a000a01fc06301f900b625a84b111ad004e03784b50025000e001803f005a006c9f48194807f000c039844b01aa00ce00c8088805b000c019807301aa))) (q (ReplayFast.packedGroup 4 0x3e0228ca8801b01146478021054212840088abc8017011462f4009808a317c022912500422aec0228c8f09422efa003c0450002012c2d0817f000e03a40b8802b21261f7404a8114800b0024002804119250026002800300420024005804100360f8c595400ba24a010400e400980520016001804b0012002c26e800d03e600040098005006e025c0b88676800b000c00681f30002002c0048021001e2a4409e84dd0026012c01080a715fa00146298cb5289e3bcc6a188210d9a551c3fe806b203a00d42818fd8801b002400180211522002c00480030096314c080802c8017312c004c00307ca002c8928009078e055c41a885710b2432c00681f3012e547c33b8cbd294a2e22006c7fd00960882004c00300be002c001804b0b42008426e8ab10002004c006800903e5003600685630ced004e0158fec801b013489283e514d61b4c26e93a9150e42cc42b885d219621e43dc875b0aa203a4225807f02360202005c0030b4e1694010800d03e6004c00a800b027a29440a18145150e02ac33b401583e6004c1f287b7009616f42d385a500420f1c0ab90bd106a21643fe81d72a0609b40b58057003243c460e401387ca012c0108011078e055c41a88590ffa540c5d3868f00ad00460108010801b000c2d385a50042003c09e800d0016) (q (ReplayFast.packedGroup 1 0x1140108c8f00160034000804b02fe004c007804f28ba00444098677219605cc0038383197a2b6401e81f2802301340228c8f0b4251744098ce7164d) (ReplayFast.packedGroup 0 0x62000c00280410012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35824 : (runProg 6 (evenMask 217) (s35824,get4 s35824 0) p35824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h20 h24 h62 h72 h80 h84 h100 h102 h103 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s35824 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R (R Z7474 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z776,Z5001,Z776,Z776⟩,⟨(R u93 Z1593 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6544,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3671,Z7690,(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1121 u24 24),(R Z5129 u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1838,(R Z5797 u102 102),Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z472,Z3880,Z472,Z472⟩,⟨Z1327,(R (R Z5268 u100 100) u102 102),Z1327,Z1327⟩,⟨Z2150,Z6076,Z2150,Z2150⟩,⟨Z2852,(R Z6971 u24 24),Z2852,Z2852⟩⟩,⟨⟨Z563,(R Z4576 u100 100),Z563,Z563⟩,⟨(R u124 Z1449 124),Z5516,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2278 124),(R (R Z6308 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3043,(R Z7341 u24 24),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,Z7512,(R u65 Z31 65)⟩,⟨Z927,(R Z5023 u102 102),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5676 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6596,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z256,Z3730,Z7770,Z256⟩,⟨Z1148,(R Z5158 u102 102),Z1148,Z1148⟩,⟨Z1945,(R (R Z5858 u62 62) u126 126),Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6810,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,Z4123,Z498,Z498⟩,⟨Z1356,Z5302,Z1356,Z1356⟩,⟨Z2186,Z6152,Z2186,Z2186⟩,⟨(R u128 Z2880 128),(R (R Z7080 u16 16) u80 80),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4672,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5545 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3093 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,Z7585,(R u65 Z67 65)⟩,⟨(R Z984 u84 84),Z5059,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5713 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2528 49),Z6666,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3771,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1187,Z5208,Z1187,Z1187⟩,⟨(R u103 Z2021 103),Z5978,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2773,Z6832,Z2773,Z2773⟩⟩,⟨⟨Z517,(R (R Z4248 u62 62) u126 126),Z517,Z517⟩,⟨Z1386,Z5439,Z1386,Z1386⟩,⟨Z2222,Z6212,Z2222,Z2222⟩,⟨Z2946,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z617 u80 80),Z4907,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1500,(R (R Z5586 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6417,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3242 128),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z7646 u24 24),(R u65 Z116 65)⟩,⟨(R (R u20 Z1015 20) u24 24),Z5101,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1822,(R (R Z5752 u62 62) u126 126),Z1822,Z1822⟩,⟨Z2574,Z6742,Z2574,Z2574⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3830,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5238 u102 102),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u8 Z2048 8),Z6016,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2820,Z6869,Z2820,Z2820⟩⟩,⟨⟨Z544,Z4471,Z544,Z544⟩,⟨Z1413,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1413,Z1413⟩,⟨Z2244,Z6272,Z2244,Z2244⟩,⟨Z3016,Z7240,Z3016,Z3016⟩⟩,⟨⟨(R Z718 u80 80),(R Z4969 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5612 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),(R Z6484 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,(R (R Z7450 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3424,(R (R Z7481 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5006,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨(R u128 Z2473 128),Z6556,(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3679,Z7706,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1127,Z5137,Z1127,Z1127⟩,⟨Z1843,(R (R (R Z5805 u62 62) u102 102) u126 126),Z1843,Z1843⟩,⟨(R u113 Z2617 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z479,Z3884,Z479,Z479⟩,⟨Z1336,(R Z5276 u100 100),Z1336,Z1336⟩,⟨Z2157,Z6090,Z2157,Z2157⟩,⟨Z2867,Z6985,Z2867,Z2867⟩⟩,⟨⟨Z568,(R Z4596 u102 102),Z568,Z568⟩,⟨(R u124 Z1458 124),(R Z5523 u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2287 124),(R (R Z6314 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3080 124),Z7370,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,Z7546,(R u1 Z37 1)⟩,⟨(R Z931 u84 84),Z5037,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5689,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6616,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3739,Z7797,(R u8 Z263 8)⟩,⟨(R Z1171 u24 24),(R Z5164 u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1950,(R (R Z5871 u62 62) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z6818 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z502,(R Z4154 u102 102),Z502,Z502⟩,⟨Z1360,Z5309,Z1360,Z1360⟩,⟨Z2192,(R (R Z6174 u16 16) u80 80),Z2192,Z2192⟩,⟨(R u128 Z2884 128),(R Z7110 u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z595,(R (R Z4688 u62 62) u126 126),Z595,Z595⟩,⟨(R u93 Z1488 93),(R Z5554 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z6358,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7414 u16 16) u80 80),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,Z7612,(R u65 Z71 65)⟩,⟨(R u20 Z991 20),(R Z5064 u102 102),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1763 u102 102),(R Z5721 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2532 49),Z6692,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3793,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1197,(R Z5213 u102 102),Z1197,Z1197⟩,⟨(R u103 Z2026 103),Z5988,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6840,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z524,(R Z4334 u102 102),Z524,Z524⟩,⟨Z1394,(R Z5444 u100 100),Z1394,Z1394⟩,⟨Z2230,Z6224,Z2230,Z2230⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7194 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4916,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z5597,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6428,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7435 u16 16) u80 80),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z7654 u24 24),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z5110,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R (R Z5760 u100 100) u102 102),Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3848,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1278,Z5246,Z1278,Z1278⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z6024,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u103 Z2827 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z548,Z4492,Z548,Z548⟩,⟨(R u20 Z1418 20),(R Z5477 u102 102),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2251,Z6284,Z2251,Z2251⟩,⟨(R Z3023 u60 60),(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z722,Z4979,Z722,Z722⟩,⟨(R u29 Z1565 29),(R Z5618 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6504,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3327,(R (R Z7455 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,Z7490,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5012 u100 100) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5662,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2492 49),Z6572,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,Z7735,(R u65 Z221 65)⟩,⟨Z1137,(R (R Z5146 u62 62) u126 126),Z1137,Z1137⟩,⟨(R Z1894 u39 39),(R Z5813 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u20 Z2638 20),Z6795,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z486,Z3958,Z486,Z486⟩,⟨Z1345,(R (R (R Z5283 u62 62) u102 102) u126 126),Z1345,Z1345⟩,⟨Z2166,Z6114,Z2166,Z2166⟩,⟨Z2872,(R (R Z7068 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z575,(R (R (R Z4615 u62 62) u102 102) u126 126),Z575,Z575⟩,⟨(R u29 Z1471 29),Z5531,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2299 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z7400 u16 16) u80 80),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R Z7571 u24 24),(R u1 Z43 1)⟩,⟨Z936,Z5042,Z936,Z936⟩,⟨Z1723,(R (R Z5696 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z6632,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z3759,Z290,Z290⟩,⟨Z1177,(R (R Z5176 u62 62) u126 126),Z1177,Z1177⟩,⟨(R u103 Z2008 103),Z5962,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2734,(R Z6822 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z506,(R (R Z4183 u62 62) u126 126),Z506,Z506⟩,⟨Z1374,(R (R Z5429 u62 62) u126 126),Z1374,Z1374⟩,⟨Z2205,(R Z6188 u24 24),Z2205,Z2205⟩,⟨(R u49 Z2895 49),Z7121,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z605,(R (R Z4702 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1492 93),Z5567,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z6376,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7421 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,(R Z7636 u24 24),(R u1 Z99 1)⟩,⟨(R u20 Z998 20),(R (R Z5071 u62 62) u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1789,Z5734,Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R Z6719 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3818,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1229,Z5224,Z1229,Z1229⟩,⟨Z2030,Z5996,Z2030,Z2030⟩,⟨Z2792,Z6849,Z2792,Z2792⟩⟩,⟨⟨Z531,Z4380,Z531,Z531⟩,⟨Z1403,(R Z5454 u100 100),Z1403,Z1403⟩,⟨Z2236,(R (R Z6236 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u124 Z2976 124),(R (R Z7199 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z671,Z4926,Z671,Z671⟩,⟨(R u93 Z1528 93),Z5602,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6452 u24 24),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R Z7439 u16 16) u80 80),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7667 u24 24),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z5116,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,(R Z5774 u100 100),Z1830,Z1830⟩,⟨(R u49 Z2589 49),Z6773,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z6052,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,(R (R Z6936 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z555,(R Z4515 u100 100),Z555,Z555⟩,⟨Z1425,(R (R Z5492 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2260,(R (R Z6296 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u124 Z3029 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4986,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5624 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6516,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3339,(R (R Z7463 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,Z7498,(R u65 Z27 65)⟩,⟨Z901,(R Z5017 u100 100),Z901,Z901⟩,⟨(R u128 Z1641 128),(R (R (R Z5670 u62 62) u100 100) u126 126),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z7749,(R u65 Z233 65)⟩,⟨Z1144,(R Z5152 u100 100),Z1144,Z1144⟩,⟨Z1936,(R (R Z5845 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u124 Z2659 124),Z6803,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z492,(R Z4088 u102 102),Z492,Z492⟩,⟨Z1350,(R (R Z5296 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2182,Z6142,Z2182,Z2182⟩,⟨Z2876,(R (R Z7072 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z585,Z4652,Z585,Z585⟩,⟨(R u29 Z1475 29),Z5538,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7404 u16 16) u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,Z7578,(R u65 Z63 65)⟩,⟨Z962,(R (R Z5052 u62 62) u126 126),Z962,Z962⟩,⟨Z1735,(R (R Z5703 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6648,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3763,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1182,Z5186,Z1182,Z1182⟩,⟨(R u103 Z2013 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2755 u62 62),(R Z6827 u24 24),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z510,Z4227,Z510,Z510⟩,⟨Z1382,(R Z5433 u100 100),Z1382,Z1382⟩,⟨Z2214,Z6200,Z2214,Z2214⟩,⟨(R u113 Z2933 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4716 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3233 u64 64),(R (R (R Z7426 u16 16) u24 24) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R Z7641 u24 24),(R u1 Z103 1)⟩,⟨(R u20 Z1005 20),(R Z5092 u100 100),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1815 u100 100),Z5742,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2555 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3824,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5233 u62 62) u126 126),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2044,Z6006,Z2044,Z2044⟩,⟨(R Z2813 u39 39),Z6857,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z539,(R (R Z4416 u62 62) u126 126),Z539,Z539⟩,⟨Z1409,(R (R Z5462 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2240,Z6256,Z2240,Z2240⟩,⟨(R Z2997 u126 126),(R Z7231 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z695 u16 16),Z4936,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),Z5607,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),(R Z6468 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,(R (R Z7445 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3656,(R Z7676 u24 24),(R u20 (R u8 Z158 8) 20)⟩,⟨(R Z1116 u24 24),Z5122,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1834,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨Z1316,Z5262,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6062,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,(R (R Z6941 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z559,(R (R Z4548 u62 62) u126 126),Z559,Z559⟩,⟨Z1442,(R (R Z5501 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u124 Z2271 124),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3033 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4995,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1583 93),Z5638,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2457 u16 16),Z6534,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3394,(R (R Z7468 u16 16) u80 80),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R (R Z7475 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5002 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2466,Z6546,Z2466,Z2466⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3672,Z7691,(R (R Z189 u72 72) u100 100)⟩,⟨Z1122,Z5131,Z1122,Z1122⟩,⟨Z1839,(R Z5798 u102 102),Z1839,Z1839⟩,⟨(R u113 Z2614 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z475,Z3881,Z475,Z475⟩,⟨Z1328,(R Z5271 u100 100),Z1328,Z1328⟩,⟨Z2151,Z6078,Z2151,Z2151⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6974 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z564,(R (R (R Z4582 u62 62) u100 100) u126 126),Z564,Z564⟩,⟨Z1451,(R (R Z5519 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u124 Z2280 124),(R (R Z6309 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3044,Z7345,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,Z7515,(R u65 Z32 65)⟩,⟨Z928,(R Z5025 u102 102),Z928,Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5678 u62 62) u102 102) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6601,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3733,Z7776,(R u8 Z260 8)⟩,⟨Z1167,(R Z5160 u102 102),Z1167,Z1167⟩,⟨Z1946,(R (R Z5862 u62 62) u126 126),Z1946,Z1946⟩,⟨(R u49 Z2693 49),Z6811,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,⟨Z1357,(R (R Z5305 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2187,Z6158,Z2187,Z2187⟩,⟨(R u128 Z2881 128),(R Z7083 u24 24),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4679,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5549 u62 62) u100 100) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3094 124),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,Z7605,(R u65 Z68 65)⟩,⟨(R Z985 u84 84),Z5060,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5715 u62 62) u100 100) u126 126),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2529 49),Z6668,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3773,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z5980,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6833,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z518,Z4252,Z518,Z518⟩,⟨Z1388,(R (R Z5441 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2223,Z6216,Z2223,Z2223⟩,⟨Z2966,(R (R Z7191 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨Z618,Z4908,Z618,Z618⟩,⟨(R u29 Z1501 29),Z5587,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6420,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3246 128),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7650 u24 24),(R u65 Z117 65)⟩,⟨Z1042,Z5104,Z1042,Z1042⟩,⟨Z1823,(R (R Z5754 u100 100) u102 102),Z1823,Z1823⟩,⟨Z2575,(R (R Z6749 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3842,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5242,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2049 8),Z6018,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2821 103),(R (R Z6886 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z545,Z4487,Z545,Z545⟩,⟨Z1414,(R Z5472 u100 100),Z1414,Z1414⟩,⟨Z2246,Z6276,Z2246,Z2246⟩,⟨Z3017,Z7241,Z3017,Z3017⟩⟩,⟨⟨(R Z719 u80 80),(R Z4970 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5613 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6488 u24 24),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3324,(R (R Z7451 u16 16) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,(R (R Z7484 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5007,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5657,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u128 Z2475 128),Z6560,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3699,Z7712,(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1132,(R Z5139 u102 102),Z1132,Z1132⟩,⟨Z1844,(R (R (R Z5809 u62 62) u102 102) u126 126),Z1844,Z1844⟩,⟨Z2626,(R (R Z6791 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z482,Z3885,Z482,Z482⟩,⟨Z1341,(R Z5278 u102 102),Z1341,Z1341⟩,⟨Z2158,Z6094,Z2158,Z2158⟩,⟨(R u128 Z2868 128),Z6987,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z569,(R Z4600 u102 102),Z569,Z569⟩,⟨(R Z1460 u84 84),Z5526,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2290 u100 100),(R (R Z6316 u16 16) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 Z3082 124),Z7371,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R Z7567 u24 24),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),Z5038,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5691 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6620,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z264,Z3741,Z7798,Z264⟩,⟨(R Z1172 u24 24),Z5172,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2004 103),Z5954,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2714 113),(R Z6819 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z503,(R Z4156 u102 102),Z503,Z503⟩,⟨Z1368,(R (R Z5312 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2197,(R (R Z6176 u16 16) u80 80),Z2197,Z2197⟩,⟨Z2885,(R Z7112 u24 24),Z2885,Z2885⟩⟩,⟨⟨Z599,Z4689,Z599,Z599⟩,⟨(R u93 Z1489 93),(R Z5555 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6360,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3098 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z87,Z3572,(R Z7633 u24 24),Z87⟩,⟨(R u20 Z992 20),Z5066,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1765,(R (R (R Z5723 u62 62) u102 102) u126 126),Z1765,Z1765⟩,⟨Z2548,Z6696,Z2548,Z2548⟩⟩,⟨⟨(R u103 Z342 103),Z3794,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1198,Z5218,Z1198,Z1198⟩,⟨(R u103 Z2027 103),Z5990,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2786 u102 102) u126 126),Z6841,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z525,Z4345,Z525,Z525⟩,⟨Z1395,Z5447,Z1395,Z1395⟩,⟨Z2231,Z6226,Z2231,Z2231⟩,⟨(R Z2970 u60 60),(R (R Z7195 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4919 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5598 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6432,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z7436 u16 16) u80 80),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z7660 u24 24),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R (R Z5113 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R Z5768 u100 100),Z1827,Z1827⟩,⟨(R u49 Z2579 49),(R Z6767 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3849,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1281 93),(R Z5248 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨Z2828,(R (R Z6933 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z550,(R (R Z4505 u62 62) u126 126),Z550,Z550⟩,⟨Z1419,(R (R (R Z5479 u62 62) u102 102) u126 126),Z1419,Z1419⟩,⟨Z2253,Z6286,Z2253,Z2253⟩,⟨(R Z3024 u60 60),(R (R Z7296 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z724,Z4980,Z724,Z724⟩,⟨(R u29 Z1566 29),(R Z5620 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),Z6508,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,(R (R Z7459 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z7491,(R u65 Z24 65)⟩,⟨Z883,(R Z5014 u100 100),Z883,Z883⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5665 u100 100),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2496 49),Z6574,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,Z7741,(R u65 Z226 65)⟩,⟨Z1140,Z5147,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5816 u62 62) u102 102) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u20 Z2641 20),Z6796,(R u20 Z2641 20),(R u20 Z2641 20)⟩⟩,⟨⟨Z488,Z4065,Z488,Z488⟩,⟨Z1347,(R Z5284 u102 102),Z1347,Z1347⟩,⟨Z2175,Z6126,Z2175,Z2175⟩,⟨Z2873,(R (R Z7069 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z579,(R (R (R Z4616 u62 62) u102 102) u126 126),Z579,Z579⟩,⟨(R u29 Z1472 29),(R Z5532 u100 100),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2301 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3086 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R Z7572 u24 24),(R u1 Z44 1)⟩,⟨(R u20 Z941 20),(R (R Z5045 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1726,Z5697,Z1726,Z1726⟩,⟨(R u113 Z2521 113),Z6636,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3760,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1179,Z5177,Z1179,Z1179⟩,⟨(R u103 Z2009 103),Z5964,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2744,(R Z6823 u24 24),Z2744,Z2744⟩⟩,⟨⟨Z507,(R (R Z4184 u62 62) u126 126),Z507,Z507⟩,⟨Z1376,Z5430,Z1376,Z1376⟩,⟨Z2209,Z6192,Z2209,Z2209⟩,⟨(R u49 Z2907 49),Z7122,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z606,(R (R Z4703 u62 62) u126 126),Z606,Z606⟩,⟨(R u93 Z1493 93),Z5568,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R Z7637 u24 24),(R u1 Z100 1)⟩,⟨(R u20 Z999 20),Z5088,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1791 u39 39),(R (R Z5736 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),Z6720,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3820,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1231,(R Z5226 u102 102),Z1231,Z1231⟩,⟨Z2041,Z6000,Z2041,Z2041⟩,⟨Z2796,Z6850,Z2796,Z2796⟩⟩,⟨⟨Z535,Z4396,Z535,Z535⟩,⟨Z1406,(R Z5455 u102 102),Z1406,Z1406⟩,⟨Z2237,Z6244,Z2237,Z2237⟩,⟨(R u124 Z2986 124),(R (R Z7200 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4930,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1529 93),Z5603,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,(R Z6456 u24 24),Z2382,Z2382⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7440 u16 16) u80 80),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3647,(R Z7668 u24 24),Z139⟩,⟨Z1091,(R Z5117 u100 100),Z1091,Z1091⟩,⟨Z1831,(R Z5775 u100 100),Z1831,Z1831⟩,⟨(R u49 Z2590 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3855,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),Z5257,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R Z6056 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2832 103),(R (R Z6938 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z556,Z4531,Z556,Z556⟩,⟨(R u20 Z1427 20),Z5493,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2266 u60 60),(R (R Z6298 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3030 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4989 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),Z5633,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),Z6520,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3347,(R (R Z7464 u16 16) u80 80),Z3347,Z3347⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R Z7501 u24 24),(R u65 Z28 65)⟩,⟨Z903,(R (R (R Z5019 u62 62) u100 100) u126 126),Z903,Z903⟩,⟨(R u128 Z1650 128),(R Z5671 u100 100),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2507 113),Z6584,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z3724,Z7750,Z244⟩,⟨Z1145,(R Z5153 u100 100),Z1145,Z1145⟩,⟨Z1937,(R (R Z5848 u62 62) u126 126),Z1937,Z1937⟩,⟨(R u124 Z2665 124),(R Z6806 u24 24),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z495,Z4108,Z495,Z495⟩,⟨Z1353,Z5297,Z1353,Z1353⟩,⟨Z2183,Z6144,Z2183,Z2183⟩,⟨(R u128 Z2877 128),(R (R Z7074 u16 16) u80 80),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4660,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7405 u16 16) u80 80),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3533,Z7581,(R u65 Z64 65)⟩,⟨Z979,Z5053,Z979,Z979⟩,⟨Z1736,(R (R Z5707 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z6656,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3764,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1183,(R (R Z5188 u62 62) u126 126),Z1183,Z1183⟩,⟨(R u103 Z2015 103),(R (R Z5972 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2756 u62 62),Z6829,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z511,Z4229,Z511,Z511⟩,⟨Z1383,(R Z5434 u102 102),Z1383,Z1383⟩,⟨Z2217,Z6204,Z2217,Z2217⟩,⟨(R u113 Z2934 113),(R Z7176 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4720,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z6408,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z7427 u16 16) u24 24) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R Z7643 u24 24),(R u1 Z104 1)⟩,⟨(R u20 Z1009 20),(R Z5093 u102 102),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1819,(R (R Z5745 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z6735,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3826,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1249 u84 84),Z5234,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u8 Z2045 8),Z6008,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2816 103),Z6858,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z541,Z4444,Z541,Z541⟩,⟨Z1410,Z5463,Z1410,Z1410⟩,⟨Z2241,Z6266,Z2241,Z2241⟩,⟨Z2999,(R Z7233 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z714,Z4959,Z714,Z714⟩,⟨(R Z1552 u126 126),(R (R Z5608 u100 100) u102 102),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2394 45),(R Z6472 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,(R (R Z7446 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3663,(R Z7679 u24 24),(R u8 Z159 8)⟩,⟨(R Z1117 u24 24),(R (R Z5125 u62 62) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1835,(R Z5782 u100 100),Z1835,Z1835⟩,⟨(R u113 Z2604 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1321,Z5264,Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z6064,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2841,(R (R Z6943 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z560,(R (R Z4556 u100 100) u102 102),Z560,Z560⟩,⟨(R u124 Z1443 124),(R (R Z5504 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2272,(R (R (R Z6304 u16 16) u24 24) u80 80),Z2272,Z2272⟩,⟨(R u124 Z3034 124),(R Z7320 u24 24),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4996,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6536,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,(R (R Z7469 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R (R Z7476 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5003 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),(R Z5653 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u128 Z2467 128),Z6548,(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3675,Z7699,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1124,Z5133,Z1124,Z1124⟩,⟨Z1840,(R (R (R Z5800 u62 62) u102 102) u126 126),Z1840,Z1840⟩,⟨(R u113 Z2615 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z476,Z3882,Z476,Z476⟩,⟨Z1329,(R Z5273 u100 100),Z1329,Z1329⟩,⟨Z2152,Z6080,Z2152,Z2152⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6977 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z565,(R (R (R Z4583 u62 62) u100 100) u126 126),Z565,Z565⟩,⟨(R u124 Z1452 124),Z5520,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2281,(R (R Z6310 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3051,Z7354,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,Z7516,(R u65 Z34 65)⟩,⟨Z929,(R (R (R Z5027 u62 62) u102 102) u126 126),Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5679 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6608,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3735,Z7777,(R u8 Z261 8)⟩,⟨(R Z1169 u24 24),(R Z5161 u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1947,(R (R Z5864 u62 62) u126 126),Z1947,Z1947⟩,⟨(R u49 Z2694 49),Z6812,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z500,Z4143,Z500,Z500⟩,⟨Z1358,Z5306,Z1358,Z1358⟩,⟨Z2188,Z6170,Z2188,Z2188⟩,⟨Z2882,Z7101,Z2882,Z2882⟩⟩,⟨⟨Z593,Z4680,Z593,Z593⟩,⟨(R u93 Z1486 93),(R Z5550 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7412 u16 16) u80 80),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,Z7606,(R u65 Z69 65)⟩,⟨(R Z986 u84 84),Z5062,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5716 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2530 49),Z6676,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,Z3774,Z314,Z314⟩,⟨Z1195,Z5210,Z1195,Z1195⟩,⟨(R u103 Z2024 103),(R Z5984 u24 24),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2782 u126 126),Z6836,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z519,Z4325,Z519,Z519⟩,⟨Z1389,Z5442,Z1389,Z1389⟩,⟨Z2224,Z6220,Z2224,Z2224⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7192 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4910,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6424,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R Z7652 u24 24),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R Z5106 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R (R Z5757 u100 100) u102 102),Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R Z6752 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3843,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1254,Z5243,Z1254,Z1254⟩,⟨(R u8 Z2050 8),Z6020,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2822,(R Z6889 u24 24),Z2822,Z2822⟩⟩,⟨⟨Z546,Z4488,Z546,Z546⟩,⟨(R u20 Z1415 20),(R Z5474 u102 102),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2247,Z6280,Z2247,Z2247⟩,⟨Z3018,Z7242,Z3018,Z3018⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4977 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z6496,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,(R (R Z7453 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R (R Z7486 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5010 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5658,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u128 Z2478 128),Z6562,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3708,Z7733,(R u1 Z195 1)⟩,⟨Z1133,Z5141,Z1133,Z1133⟩,⟨Z1871,(R Z5810 u102 102),Z1871,Z1871⟩,⟨Z2628,Z6793,Z2628,Z2628⟩⟩,⟨⟨Z483,Z3886,Z483,Z483⟩,⟨Z1342,(R Z5279 u102 102),Z1342,Z1342⟩,⟨Z2159,Z6102,Z2159,Z2159⟩,⟨Z2870,Z6989,Z2870,Z2870⟩⟩,⟨⟨Z573,(R Z4608 u102 102),Z573,Z573⟩,⟨(R u29 Z1468 29),Z5527,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7398 u16 16) u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R Z7568 u24 24),(R u1 Z40 1)⟩,⟨(R Z933 u84 84),(R (R Z5040 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5693,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6624,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z3756,Z7801,Z267⟩,⟨(R Z1173 u24 24),Z5173,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2006 103),Z5956,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2720 113),(R Z6820 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z504,Z4165,Z504,Z504⟩,⟨Z1369,(R Z5422 u102 102),Z1369,Z1369⟩,⟨Z2198,Z6180,Z2198,Z2198⟩,⟨(R u128 Z2886 128),(R Z7113 u24 24),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z600,Z4692,Z600,Z600⟩,⟨(R u93 Z1490 93),(R (R (R Z5557 u62 62) u102 102) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z6362,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3102 124),(R (R Z7416 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R Z7634 u24 24),(R u1 Z89 1)⟩,⟨(R u20 Z993 20),Z5068,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1786 u39 39),(R Z5724 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2549 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z343,Z3799,Z343,Z343⟩,⟨Z1199,(R (R Z5220 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u103 Z2028 103),Z5992,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2787,Z6842,Z2787,Z2787⟩⟩,⟨⟨Z529,(R (R Z4363 u62 62) u126 126),Z529,Z529⟩,⟨Z1396,(R (R Z5452 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2232,(R (R Z6234 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7196 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4920,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5599 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6440,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 Z3299 128),(R (R Z7437 u16 16) u80 80),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7661 u24 24),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z5114,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R Z5769 u100 100),Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6769,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3852,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),(R Z5249 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z6034,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z551,(R (R Z4507 u62 62) u126 126),Z551,Z551⟩,⟨(R u20 Z1421 20),(R Z5480 u102 102),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2255,Z6288,Z2255,Z2255⟩,⟨(R u124 Z3026 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z741,(R Z4981 u100 100),Z741,Z741⟩,⟨(R u29 Z1567 29),(R Z5621 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z6510,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,(R (R Z7461 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,Z7494,(R u65 Z25 65)⟩,⟨(R u20 Z894 20),(R Z5015 u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5666 u100 100),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2499 49),Z6576,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,Z7742,(R u65 Z227 65)⟩,⟨Z1142,(R (R Z5148 u100 100) u102 102),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5841 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u20 Z2647 20),Z6799,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z489,(R Z4081 u100 100),Z489,Z489⟩,⟨Z1348,Z5292,Z1348,Z1348⟩,⟨Z2176,Z6130,Z2176,Z2176⟩,⟨(R u128 Z2874 128),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z580,(R Z4620 u102 102),Z580,Z580⟩,⟨(R u29 Z1473 29),(R Z5533 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3087 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,(R Z7575 u24 24),(R u1 Z45 1)⟩,⟨(R u20 Z942 20),Z5046,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1729,(R (R Z5700 u62 62) u126 126),Z1729,Z1729⟩,⟨Z2522,Z6640,Z2522,Z2522⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3761,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1180,(R (R Z5181 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u103 Z2010 103),Z5966,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2746,(R Z6824 u24 24),Z2746,Z2746⟩⟩,⟨⟨Z508,Z4211,Z508,Z508⟩,⟨Z1380,Z5431,Z1380,Z1380⟩,⟨Z2211,Z6194,Z2211,Z2211⟩,⟨(R u113 Z2921 113),Z7125,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z611,(R (R Z4704 u62 62) u126 126),Z611,Z611⟩,⟨(R u93 Z1494 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6392,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R Z7638 u24 24),(R u1 Z101 1)⟩,⟨(R u20 Z1003 20),Z5089,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z1808 103),Z5737,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),Z6723,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3821,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1236,Z5230,Z1236,Z1236⟩,⟨Z2042,Z6002,Z2042,Z2042⟩,⟨Z2802,Z6851,Z2802,Z2802⟩⟩,⟨⟨Z536,(R (R Z4413 u62 62) u126 126),Z536,Z536⟩,⟨Z1407,Z5457,Z1407,Z1407⟩,⟨Z2238,(R Z6248 u24 24),Z2238,Z2238⟩,⟨(R u124 Z2987 124),(R Z7227 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4932,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),Z5604,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z6460 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R Z3314 u126 126) 128),(R (R Z7442 u16 16) u80 80),(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R Z7673 u24 24),Z141⟩,⟨Z1095,(R Z5118 u102 102),Z1095,Z1095⟩,⟨Z1832,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1832,Z1832⟩,⟨(R u49 Z2591 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3856,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,(R Z5259 u102 102),Z1304,Z1304⟩,⟨(R u109 Z2116 109),Z6058,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2833 103),(R (R Z6939 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z557,(R (R Z4545 u62 62) u126 126),Z557,Z557⟩,⟨(R u20 Z1430 20),(R (R Z5497 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2268 u60 60),(R (R Z6300 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3031 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4990,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6524,Z2435,Z2435⟩,⟨Z3392,(R (R Z7465 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3458,(R Z7506 u24 24),(R u65 Z29 65)⟩,⟨Z908,(R Z5020 u100 100),Z908,Z908⟩,⟨(R Z1653 u80 80),(R Z5673 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2508 113),Z6588,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z3726,Z7752,Z247⟩,⟨Z1146,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1146,Z1146⟩,⟨Z1940,(R (R Z5852 u62 62) u126 126),Z1940,Z1940⟩,⟨(R (R Z2677 u84 84) u100 100),Z6807,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z496,(R (R Z4115 u62 62) u126 126),Z496,Z496⟩,⟨Z1354,Z5298,Z1354,Z1354⟩,⟨Z2184,Z6146,Z2184,Z2184⟩,⟨Z2878,(R (R Z7075 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4667 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1477 29),Z5541,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7406 u16 16) u80 80),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3534,Z7582,(R u65 Z65 65)⟩,⟨Z980,(R (R Z5056 u62 62) u126 126),Z980,Z980⟩,⟨Z1737,(R (R Z5708 u100 100) u102 102),Z1737,Z1737⟩,⟨(R u49 Z2526 49),Z6660,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1184,Z5189,Z1184,Z1184⟩,⟨(R u103 Z2016 103),Z5974,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2757,Z6830,Z2757,Z2757⟩⟩,⟨⟨Z512,Z4232,Z512,Z512⟩,⟨Z1384,Z5436,Z1384,Z1384⟩,⟨Z2219,Z6208,Z2219,Z2219⟩,⟨(R u113 Z2939 113),Z7180,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z615,(R (R Z4731 u62 62) u126 126),Z615,Z615⟩,⟨(R u93 Z1498 93),Z5580,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6412,Z2329,Z2329⟩,⟨(R Z3235 u64 64),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z113,Z3617,(R Z7644 u24 24),Z113⟩,⟨(R (R u20 Z1010 20) u24 24),Z5095,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1820,Z5746,Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R Z6736 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3827,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5235,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u8 Z2046 8),Z6012,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2817,Z6863,Z2817,Z2817⟩⟩,⟨⟨Z542,(R (R Z4463 u62 62) u126 126),Z542,Z542⟩,⟨Z1411,(R (R Z5464 u100 100) u102 102),Z1411,Z1411⟩,⟨Z2242,Z6268,Z2242,Z2242⟩,⟨Z3011,Z7238,Z3011,Z3011⟩⟩,⟨⟨Z715,(R (R Z4964 u62 62) u126 126),Z715,Z715⟩,⟨Z1553,(R Z5610 u100 100),Z1553,Z1553⟩,⟨(R u45 Z2395 45),(R Z6476 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,(R (R Z7447 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3665,Z7688,(R u20 (R u8 Z160 8) 20)⟩,⟨(R Z1118 u24 24),Z5126,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1836,(R (R (R Z5784 u62 62) u100 100) u126 126),Z1836,Z1836⟩,⟨(R u113 Z2605 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z465,Z3868,Z465,Z465⟩,⟨Z1322,(R (R Z5266 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2133,Z6072,Z2133,Z2133⟩,⟨Z2843,(R (R Z6944 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z561,(R Z4564 u100 100),Z561,Z561⟩,⟨Z1445,Z5505,Z1445,Z1445⟩,⟨(R u124 Z2274 124),(R (R Z6305 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3035 124),(R Z7332 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4997,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6540,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3397,(R (R Z7471 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3422,(R (R Z7477 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5005,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,(R Z5654 u102 102),Z1604,Z1604⟩,⟨Z2472,Z6552,Z2472,Z2472⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3677,Z7705,(R (R Z191 u84 84) u100 100)⟩,⟨Z1125,(R (R Z5136 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1841,(R Z5801 u102 102),Z1841,Z1841⟩,⟨(R u113 Z2616 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,⟨Z1335,(R (R (R Z5275 u62 62) u100 100) u126 126),Z1335,Z1335⟩,⟨Z2156,Z6084,Z2156,Z2156⟩,⟨(R (R Z2866 u24 24) u64 64),Z6982,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z567,(R (R (R Z4584 u62 62) u100 100) u126 126),Z567,Z567⟩,⟨(R u124 Z1455 124),Z5521,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2284 124),(R (R Z6312 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7356,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z7519,Z35⟩,⟨(R Z930 u84 84),(R Z5028 u102 102),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5688,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6612,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3737,Z7782,(R u8 Z262 8)⟩,⟨(R Z1170 u24 24),(R (R (R Z5163 u62 62) u102 102) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1948,(R (R Z5868 u62 62) u126 126),Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z6815,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z501,(R Z4152 u100 100),Z501,Z501⟩,⟨Z1359,(R (R Z5308 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2189,Z6172,Z2189,Z2189⟩,⟨(R u128 Z2883 128),(R Z7107 u24 24),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z594,(R (R Z4687 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1487 93),(R Z5552 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z6350,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7413 u16 16) u80 80),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,Z7607,(R u65 Z70 65)⟩,⟨Z988,(R Z5063 u100 100),Z988,Z988⟩,⟨(R Z1762 u100 100),(R Z5718 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2531 49),Z6680,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z340,Z3782,Z340,Z340⟩,⟨Z1196,Z5211,Z1196,Z1196⟩,⟨(R u103 Z2025 103),Z5986,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6839,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z522,(R Z4329 u100 100),Z522,Z522⟩,⟨Z1391,Z5443,Z1391,Z1391⟩,⟨Z2229,Z6222,Z2229,Z2229⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7193 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4911 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z6426,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7434 u16 16) u80 80),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R Z7653 u24 24),(R u65 Z125 65)⟩,⟨(R u29 Z1057 29),Z5108,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,(R (R (R (R Z5759 u62 62) u100 100) u102 102) u126 126),Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6756,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3847,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R (R Z5245 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2064 103),Z6022,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2823 103),(R (R Z6902 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z547,Z4490,Z547,Z547⟩,⟨Z1416,(R Z5476 u102 102),Z1416,Z1416⟩,⟨Z2249,Z6282,Z2249,Z2249⟩,⟨(R Z3022 u60 60),(R (R Z7293 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4978,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5616 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z6500,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3326,(R (R Z7454 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R Z7489 u24 24),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5011,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5661 u62 62) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2483 u80 80),Z6564,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,Z7734,(R u1 Z206 1)⟩,⟨Z1134,Z5143,Z1134,Z1134⟩,⟨(R u45 Z1879 45),(R (R (R Z5812 u62 62) u102 102) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u20 Z2635 20),(R Z6794 u24 24),(R u20 Z2635 20),(R u20 Z2635 20)⟩⟩,⟨⟨Z485,Z3950,Z485,Z485⟩,⟨Z1344,(R Z5280 u102 102),Z1344,Z1344⟩,⟨Z2161,Z6108,Z2161,Z2161⟩,⟨(R u128 Z2871 128),(R (R Z7038 u16 16) u80 80),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z574,(R (R (R Z4613 u62 62) u102 102) u126 126),Z574,Z574⟩,⟨(R u29 Z1470 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R Z7570 u24 24),(R u1 Z42 1)⟩,⟨Z934,Z5041,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5694,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6630,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z281,Z3758,Z7818,Z281⟩,⟨Z1175,Z5174,Z1175,Z1175⟩,⟨(R u103 Z2007 103),Z5958,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2731,(R Z6821 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z505,Z4176,Z505,Z505⟩,⟨Z1370,Z5424,Z1370,Z1370⟩,⟨Z2199,Z6184,Z2199,Z2199⟩,⟨Z2889,Z7118,Z2889,Z2889⟩⟩,⟨⟨Z601,(R (R Z4701 u62 62) u126 126),Z601,Z601⟩,⟨(R u93 Z1491 93),(R Z5558 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6364,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7417 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3577,(R Z7635 u24 24),(R u1 Z92 1)⟩,⟨(R u20 Z997 20),Z5069,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1788 u39 39),Z5732,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),Z6718,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3811,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1200,Z5221,Z1200,Z1200⟩,⟨(R u103 Z2029 103),Z5994,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2789,Z6848,Z2789,Z2789⟩⟩,⟨⟨Z530,(R (R Z4364 u62 62) u126 126),Z530,Z530⟩,⟨Z1400,Z5453,Z1400,Z1400⟩,⟨Z2235,(R (R Z6235 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u124 Z2975 124),(R (R Z7197 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4923,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5601,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z6444,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7438 u16 16) u80 80),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R Z7662 u24 24),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z5115,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,(R (R (R Z5772 u62 62) u100 100) u126 126),Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6771,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3853,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2107,Z6036,Z2107,Z2107⟩,⟨(R u103 Z2830 103),(R (R Z6935 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z554,(R (R Z4508 u62 62) u126 126),Z554,Z554⟩,⟨(R u20 Z1424 20),Z5490,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2257,(R (R Z6294 u16 16) u80 80),Z2257,Z2257⟩,⟨(R u124 Z3028 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4984,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z5623 u62 62) u102 102) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6512,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3337,(R (R Z7462 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,Z7495,(R u65 Z26 65)⟩,⟨Z900,(R Z5016 u100 100),Z900,Z900⟩,⟨Z1637,(R Z5667 u100 100),Z1637,Z1637⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,Z7748,(R u65 Z232 65)⟩,⟨Z1143,(R Z5150 u100 100),Z1143,Z1143⟩,⟨Z1934,Z5842,Z1934,Z1934⟩,⟨(R Z2649 u60 60),Z6800,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z491,(R Z4083 u100 100),Z491,Z491⟩,⟨Z1349,Z5294,Z1349,Z1349⟩,⟨Z2177,Z6132,Z2177,Z2177⟩,⟨(R u128 Z2875 128),(R (R Z7071 u16 16) u80 80),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z581,Z4649,Z581,Z581⟩,⟨(R u29 Z1474 29),Z5537,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3088 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R Z7576 u24 24),(R u65 Z62 65)⟩,⟨(R u20 Z944 20),(R (R Z5049 u62 62) u126 126),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1730,Z5701,Z1730,Z1730⟩,⟨(R u49 Z2523 49),Z6644,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3762,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1181,(R (R Z5185 u62 62) u126 126),Z1181,Z1181⟩,⟨(R u103 Z2011 103),Z5968,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2750,(R Z6825 u24 24),Z2750,Z2750⟩⟩,⟨⟨Z509,(R Z4220 u102 102),Z509,Z509⟩,⟨Z1381,Z5432,Z1381,Z1381⟩,⟨Z2212,Z6196,Z2212,Z2212⟩,⟨(R u113 Z2928 113),Z7130,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4715 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1495 93),Z5571,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z6404 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R Z7639 u24 24),(R u1 Z102 1)⟩,⟨(R u20 Z1004 20),Z5090,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z1809 103),(R (R Z5741 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2554 113),Z6725,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3823,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1242,Z5231,Z1242,Z1242⟩,⟨(R u8 Z2043 8),Z6004,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2810 u39 39),Z6856,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z537,(R (R Z4415 u62 62) u126 126),Z537,Z537⟩,⟨Z1408,Z5458,Z1408,Z1408⟩,⟨Z2239,Z6254,Z2239,Z2239⟩,⟨(R u124 Z2988 124),(R Z7230 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4935 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),(R Z6464 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3317,(R (R Z7444 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3654,(R Z7674 u24 24),(R u8 Z154 8)⟩,⟨Z1114,Z5120,Z1114,Z1114⟩,⟨Z1833,(R Z5778 u100 100),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3857,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1307,Z5261,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6060,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,(R (R Z6940 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z558,(R (R Z4547 u62 62) u126 126),Z558,Z558⟩,⟨Z1440,Z5498,Z1440,Z1440⟩,⟨Z2269,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2269,Z2269⟩,⟨(R u124 Z3032 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z767,Z4991,Z767,Z767⟩,⟨(R u93 Z1582 93),Z5637,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2456 u64 64),Z6528,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3393,(R (R Z7466 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3460,(R Z7507 u24 24),(R u65 Z30 65)⟩,⟨Z926,(R Z5022 u102 102),Z926,Z926⟩,⟨Z1659,(R Z5674 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2509 113),Z6592,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3729,Z7769,(R u8 Z249 8)⟩,⟨Z1147,(R Z5156 u100 100),Z1147,Z1147⟩,⟨Z1943,(R (R Z5855 u62 62) u126 126),Z1943,Z1943⟩,⟨Z2681,Z6808,Z2681,Z2681⟩⟩,⟨⟨Z497,(R (R Z4116 u62 62) u126 126),Z497,Z497⟩,⟨Z1355,(R (R Z5301 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2185,Z6148,Z2185,Z2185⟩,⟨Z2879,(R (R Z7076 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4668 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5542 u100 100) u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3092 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z7584,(R u65 Z66 65)⟩,⟨(R Z983 u84 84),Z5058,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1758,(R Z5710 u100 100),Z1758,Z1758⟩,⟨(R u49 Z2527 49),Z6664,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3767,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1186,(R (R Z5192 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2019 103),Z5976,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2764,Z6831,Z2764,Z2764⟩⟩,⟨⟨Z513,(R (R Z4247 u62 62) u126 126),Z513,Z513⟩,⟨Z1385,Z5438,Z1385,Z1385⟩,⟨Z2220,Z6210,Z2220,Z2220⟩,⟨Z2942,(R (R Z7188 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4732 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z6416,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R Z7645 u24 24),(R u65 Z115 65)⟩,⟨(R (R u20 Z1014 20) u24 24),(R (R Z5100 u62 62) u126 126),(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1821,(R (R Z5748 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6737,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3829,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R Z1251 u72 72),(R Z5237 u100 100),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2047,Z6014,Z2047,Z2047⟩,⟨(R u103 Z2819 103),Z6864,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z543,(R (R Z4464 u62 62) u126 126),Z543,Z543⟩,⟨Z1412,(R Z5466 u100 100),Z1412,Z1412⟩,⟨Z2243,Z6270,Z2243,Z2243⟩,⟨Z3012,Z7239,Z3012,Z3012⟩⟩,⟨⟨Z716,Z4968,Z716,Z716⟩,⟨(R u29 Z1554 29),(R Z5611 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),(R Z6480 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3321,(R (R Z7448 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3668,Z7689,(R u20 Z161 20)⟩,⟨(R Z1119 u24 24),Z5127,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1837,(R (R (R Z5788 u62 62) u100 100) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨Z1323,Z5267,Z1323,Z1323⟩,⟨Z2136,Z6074,Z2136,Z2136⟩,⟨Z2846,Z6960,Z2846,Z2846⟩⟩,⟨⟨Z562,(R Z4568 u100 100),Z562,Z562⟩,⟨(R u124 Z1446 124),(R (R Z5508 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2275,(R (R Z6306 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3038,(R Z7336 u24 24),Z3038,Z3038⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5000 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1592 93),Z5646,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6542,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3399,(R (R Z7472 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35824 ok35824)
