import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s19410 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1134992877669023772) (lf 548869) (lf 548869)) (node (lf 64325255864357) (lf 116560447045686) (lf 64325255864357) (lf 64325255864357)) (lf 942181) (lf 3522847)) (node (node (lf 7379454313395251101828) (lf 136349106503758) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 46734143692805) (lf 138553498501216) (lf 46734143692805) (lf 46734143692805)) (lf 136904835899593) (lf 3285391)) (node (node (lf 7822230220957683957892) (lf 9297978755151535980574) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 130306155323589) (lf 7231862349700968775702) (lf 130306155323589) (lf 130306155323589)) (lf 136905641205973) (lf 878301993499017246)) (node (node (lf 99517145063557) (lf 7084360466799689891884) (lf 99517145063557) (lf 99517145063557)) (node (lf 65426781003799) (lf 8560226107782356140102) (lf 65426781003799) (lf 65426781003799)) (lf 141304224719085) (lf 12886237248))) (node (node (node (lf 872488965) (lf 138549740568700) (lf 872488965) (lf 872488965)) (node (lf 65424633159703) (lf 1135012667535769664) (lf 65424633159703) (lf 65424633159703)) (lf 1892547) (lf 3359031)) (node (node (lf 95117487743109) (lf 9371657643955939688476) (lf 95117487743109) (lf 95117487743109)) (node (lf 1035945575462789314) (lf 82472499068936) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1941613) (lf 3506557)) (node (node (lf 118208171532435) (lf 117658348077086) (lf 118208171532435) (lf 118208171532435)) (node (lf 61028197556239) (lf 8781541981979301953572) (lf 61028197556239) (lf 61028197556239)) (lf 69826975260727) (lf 112163273637964)) (node (node (lf 127005875314855) (lf 138550008840236) (lf 127005875314855) (lf 127005875314855)) (node (lf 1827037) (lf 1153051260938453072) (lf 1827037) (lf 1827037)) (lf 141304358969569) (lf 954875284275494988))) (node (node (node (lf 7231862348606289805445) (lf 954862086713409588) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1581237) (lf 13422411848) (lf 1581237) (lf 1581237)) (lf 15906709733) (lf 3457353)) (node (node (lf 783705509597364358) (lf 116558702215196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12101532526851584983048) (lf 1153051256106614792) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 13503516619794991923246) (lf 98965710725172)) (node (node (lf 10551960982613777399830) (lf 1116991674909655092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 123159329702032) (lf 114360350015526) (lf 123159329702032) (lf 123159329702032)) (lf 135805995245751) (lf 864786790262095907)) (node (node (lf 7181017131) (lf 117659421818926) (lf 7181017131) (lf 7181017131)) (lf 9298167940976408625308) (lf 3416479) (lf 14362894422))) (node (node (node (lf 13355835527) (lf 918839886764146752) (lf 13355835527) (lf 13355835527)) (node (lf 4228243487) (lf 1008923970718318670) (lf 4228243487) (lf 4228243487)) (lf 6912794663) (lf 3375457)) (node (node (lf 1220629) (lf 9371729702649489375262) (lf 1220629) (lf 1220629)) (node (lf 99740291179273090748661770) (lf 107761669537806) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68727597867093) (lf 139647641436227)) (node (node (lf 1008911880251736208) (lf 13691584588) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1531270608053633044) (lf 7674737355146901635140) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 141303956300021) (lf 864791188510081078)) (node (node (lf 3154436111) (lf 918833285265195060) (lf 3154436111) (lf 3154436111)) (lf 1144037465621446814) (lf 3244303) (lf 17046683715)))) (node (node (node (node (lf 548883) (lf 86871082909726) (lf 548883) (lf 548883)) (node (lf 11363716797751741530148) (lf 139650191573046) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 843843) (lf 3260709)) (node (node (lf 9597722763) (lf 1117009265485086804) (lf 9597722763) (lf 9597722763)) (node (lf 125908377215173) (lf 139654889193596) (lf 125908377215173) (lf 125908377215173)) (lf 1117020816129425608) (lf 3277173)) (node (node (lf 30238650327047) (lf 9298023791147809767454) (lf 30238650327047) (lf 30238650327047)) (node (lf 130305886822541) (lf 107762206408726) (lf 130305886822541) (lf 130305886822541)) (lf 139104664330421) (lf 954870333990141982)) (node (node (lf 8412490009117514285188) (lf 100067101294636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 135804116164807) (lf 134153707094086) (lf 135804116164807) (lf 135804116164807)) (lf 14093884496544365527102) (lf 918844288233209928))) (node (node (node (lf 2483134469) (lf 94567664304172) (lf 2483134469) (lf 2483134469)) (node (lf 16510279830) (lf 9298113881832055013440) (lf 16510279830) (lf 16510279830)) (lf 1990851) (lf 3277113)) (node (node (lf 7527046286980976582794) (lf 1144006674798854172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1035945575395639430) (lf 1153029265873731592) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68726792233005) (lf 3408255)) (node (node (lf 1237129) (lf 136350046027806) (lf 1237129) (lf 1237129)) (node (lf 1712209) (lf 114360215797796) (lf 1712209) (lf 1712209)) (lf 113038991888536552793096246) (lf 1376419)) (node (node (lf 8486322021408760414342) (lf 7379562416274619760686) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1827019) (lf 17181769832) (lf 1827019) (lf 1827019)) (lf 141303956119745) (lf 117660831105102))) (node (node (node (lf 4764803079) (lf 1135006071808557108) (lf 4764803079) (lf 4764803079)) (node (lf 1482909) (lf 9298122893429356281928) (lf 1482909) (lf 1482909)) (lf 16443613413) (lf 3359055)) (node (node (lf 9731956873) (lf 138548935098396) (lf 9731956873) (lf 9731956873)) (node (lf 128107132035271) (lf 1153011673955860492) (lf 128107132035271) (lf 128107132035271)) (lf 131407344877742) (lf 109964250185800)) (node (node (lf 122606218043535) (lf 100066833055798) (lf 122606218043535) (lf 122606218043535)) (node (lf 102158438002440724053245970) (lf 1153051258119880742) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 135805189939383) (lf 1135002771930857507)) (node (node (lf 3020251149) (lf 139649654702126) (lf 3020251149) (lf 3020251149)) (lf 8523620447) (lf 3547567) (lf 1144031961552699459))) (node (node (node (lf 145136138895364) (lf 1116998270368809024) (lf 145136138895364) (lf 145136138895364)) (node (lf 175926223028280) (lf 1144037459110920270) (lf 175926223028280) (lf 175926223028280)) (lf 15638257831) (lf 3490145)) (node (node (lf 46731190509573) (lf 7822230222052832739358) (lf 46731190509573) (lf 46731190509573)) (node (lf 1053954476615417994) (lf 127552879132686) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 112434676557187077582389332) (lf 878300893853155356)) (node (node (lf 417827) (lf 138549740404814) (lf 417827) (lf 417827)) (node (lf 134705007206597) (lf 8560226106682844512324) (lf 134705007206597) (lf 134705007206597)) (lf 1153058410315284712) (lf 963877534855512118)) (node (node (lf 11745411214) (lf 8265105214304626065460) (lf 11745411214) (lf 11745411214)) (lf 23623114846) (lf 3277079) (lf 711654512695427100)))) (node (node (node (node (lf 1597573) (lf 1134993977180651550) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 9150485886046581620800) (lf 1499191) (lf 1499191)) (lf 106994141370981130044981282) (lf 3227943)) (node (node (lf 24740957888523) (lf 15033565280) (lf 24740957888523) (lf 24740957888523)) (node (lf 125908377182341) (lf 1044909888595886088) (lf 125908377182341) (lf 125908377182341)) (lf 1117020816129196200) (lf 3342711)) (node (node (lf 12282159251) (lf 954849988058923038) (lf 12282159251) (lf 12282159251)) (node (lf 8707854109071898132620) (lf 7305658340891777351716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298276040563618382004) (lf 1116999920575774750)) (node (node (lf 10846928735012479320070) (lf 7896071249239915102252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1108007568553951430) (lf 1153055658313941062) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140204310388959) (lf 963880284506996808))) (node (node (node (lf 4630814725) (lf 11678122030) (lf 4630814725) (lf 4630814725)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (lf 7047258181) (lf 3375425)) (node (node (lf 43432789794823) (lf 100066027552796) (lf 43432789794823) (lf 43432789794823)) (node (lf 40136939708425) (lf 8560226073697495678984) (lf 40136939708425) (lf 40136939708425)) (lf 139104127590605) (lf 3539327)) (node (node (lf 253979) (lf 11544100908) (lf 253979) (lf 253979)) (node (lf 53331750395977) (lf 134151425392676) (lf 53331750395977) (lf 53331750395977)) (lf 140204444672231) (lf 139649252352126)) (node (node (lf 128104447402121) (lf 9371810776238875213870) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101305037) (lf 135255903092846) (lf 15101305037) (lf 15101305037)) (lf 1157564758855778496) (lf 139651063988302))) (node (node (node (lf 2617434119) (lf 918834389206007862) (lf 2617434119) (lf 2617434119)) (node (lf 2072733) (lf 139651399532616) (lf 2072733) (lf 2072733)) (lf 15369543845) (lf 3391829)) (node (node (lf 114908697043081) (lf 7527046288075924013086) (lf 114908697043081) (lf 114908697043081)) (node (lf 1044949476249747652) (lf 1153030365653811212) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7986896979) (lf 117658684096598)) (node (node (lf 1581215) (lf 1135007172930797622) (lf 1581215) (lf 1581215)) (node (lf 16309215443) (lf 13153894456) (lf 16309215443) (lf 16309215443)) (lf 9150697582724241866934) (lf 900818886352986164)) (node (node (lf 7315234853) (lf 7527136372163099492404) (lf 7315234853) (lf 7315234853)) (lf 8523604047) (lf 3260681) (lf 15033172035))) (node (node (node (lf 13490004103) (lf 13422952520) (lf 13490004103) (lf 13490004103)) (node (lf 614467) (lf 123159530176596) (lf 614467) (lf 614467)) (lf 16577781959) (lf 3309923)) (node (node (lf 14295408787) (lf 9150395795362336374814) (lf 14295408787) (lf 14295408787)) (node (lf 44535388872717) (lf 90169885884436) (lf 44535388872717) (lf 44535388872717)) (lf 112434676557187076642734132) (lf 1008913529384468508)) (node (node (lf 29140078338053) (lf 15033761888) (lf 29140078338053) (lf 29140078338053)) (node (lf 990909030104334484) (lf 129755526299716) (lf 990909030104334484) (lf 990909030104334484)) (lf 140754200477928) (lf 1116999922186387510)) (node (node (lf 130853629116558) (lf 138550545711156) (lf 130853629116558) (lf 130853629116558)) (lf 15101321425) (lf 3440925) (lf 819740903752515612)))) (node (node (node (node (lf 1597579) (lf 11275468878) (lf 1597579) (lf 1597579)) (node (lf 31339772698647) (lf 112163071557696) (lf 31339772698647) (lf 31339772698647)) (lf 1876163) (lf 3244331)) (node (node (lf 9887797121271134789636) (lf 1135043455203901560) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1630279) (lf 16375570548) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 3219847)) (node (node (lf 14429708439) (lf 1134993975838097438) (lf 14429708439) (lf 14429708439)) (node (lf 44535523106831) (lf 1107975676205924388) (lf 44535523106831) (lf 44535523106831)) (lf 69827109511255) (lf 98967321215011)) (node (node (lf 100617059377319) (lf 11543363628) (lf 100617059377319) (lf 100617059377319)) (node (lf 1108007568553853078) (lf 134154378182736) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140204243271902) (lf 1135017065582231587))) (node (node (node (lf 10000375941) (lf 864790094165835828) (lf 10000375941) (lf 10000375941)) (node (lf 516147) (lf 7822338331533634011208) (lf 516147) (lf 516147)) (lf 7315693605) (lf 3547567)) (node (node (lf 96216999387271) (lf 9371810766343270563868) (lf 96216999387271) (lf 96216999387271)) (node (lf 57729796874309) (lf 134149546344456) (lf 57729796874309) (lf 57729796874309)) (lf 1135037413930401964) (lf 107212988088350)) (node (node (lf 156132597514252) (lf 11678318638) (lf 156132597514252) (lf 156132597514252)) (node (lf 123159329734856) (lf 107763280150566) (lf 123159329734856) (lf 123159329734856)) (lf 136905775440055) (lf 900827139401121836)) (node (node (lf 1044928033423917192) (lf 954858784151945262) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14832803997) (lf 3219847) (lf 14228676692))) (node (node (node (lf 11208302727) (lf 1116992772810670134) (lf 11208302727) (lf 11208302727)) (node (lf 4362592287) (lf 116561923440716) (lf 4362592287) (lf 4362592287)) (lf 7986864231) (lf 3539287)) (node (node (lf 1543675923) (lf 9150359766565317345310) (lf 1543675923) (lf 1543675923)) (node (lf 1044949476249731208) (lf 1153051256375050252) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 135256306770130) (lf 1179715)) (node (node (lf 1843357) (lf 109962437705800) (lf 1843357) (lf 1843357)) (node (lf 64327135158341) (lf 140751447654456) (lf 64327135158341) (lf 64327135158341)) (lf 66528440393785) (lf 12080144436)) (node (node (lf 129753983254668) (lf 9298023803242437673012) (lf 129753983254668) (lf 129753983254668)) (lf 17114603743) (lf 3195149) (lf 16644595832))) (node (node (node (lf 11342585993) (lf 1135019265948090444) (lf 11342585993) (lf 11342585993)) (node (lf 1663171) (lf 123159664394326) (lf 1663171) (lf 1663171)) (lf 1621353597059760200) (lf 3178861)) (node (node (lf 12147925125) (lf 7822239229252087496734) (lf 12147925125) (lf 12147925125)) (node (lf 114912724082885) (lf 1153035863748902932) (lf 114912724082885) (lf 114912724082885)) (lf 139104664576213) (lf 1135014318951071772)) (node (node (lf 10773348927598900822020) (lf 16912810108) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1098999269653250196) (lf 17181474884) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2072701) (lf 954868679756505152)) (node (node (lf 1482805) (lf 9371810780636921724982) (lf 1482805) (lf 1482805)) (lf 17248821469) (lf 3359007) (lf 85771571281948))))) (node (node (node (node (node (lf 90119) (lf 1144000076923781148) (lf 90119) (lf 90119)) (node (lf 64325255864341) (lf 123157516910646) (lf 64325255864341) (lf 64325255864341)) (lf 827459) (lf 3178789)) (node (node (lf 1138699) (lf 138548129792078) (lf 1138699) (lf 1138699)) (node (lf 97926681079912863791333380) (lf 139653010145376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136904835899561) (lf 3309935)) (node (node (lf 1237015) (lf 864777995108745246) (lf 1237015) (lf 1237015)) (node (lf 114912724033677) (lf 90170020102166) (lf 114912724033677) (lf 114912724033677)) (lf 136905641205941) (lf 900827138461597726)) (node (node (lf 125906229469349) (lf 8264952087519248678956) (lf 125906229469349) (lf 125906229469349)) (node (lf 65426780905495) (lf 1153035867104346182) (lf 65426780905495) (lf 65426780905495)) (lf 1153060609204256988) (lf 12885450816))) (node (node (node (lf 2483101701) (lf 139649252196478) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730989123407855638) (lf 1144019866924728384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892515) (lf 3424567)) (node (node (lf 112709673787525) (lf 810740302372831260) (lf 112709673787525) (lf 112709673787525)) (node (lf 963880284776317062) (lf 1153012773199069192) (lf 963880284776317062) (lf 963880284776317062)) (lf 68726792478797) (lf 3539325)) (node (node (lf 118209782210711) (lf 9371909846634584522782) (lf 118209782210711) (lf 118209782210711)) (node (lf 61028197523471) (lf 9002902910864219226148) (lf 61028197523471) (lf 61028197523471)) (lf 69826975162455) (lf 116561320149076)) (node (node (lf 100617059360903) (lf 8264952088618760306734) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810643) (lf 1153052360450097232) (lf 1810643) (lf 1810643)) (lf 141304358969537) (lf 13691805772))) (node (node (node (lf 1006706695) (lf 1008905282241953844) (lf 1006706695) (lf 1006706695)) (node (lf 1581229) (lf 1135017065582280776) (lf 1581229) (lf 1581229)) (lf 16443580645) (lf 3244363)) (node (node (lf 783713206245908618) (lf 117658213859356) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 114912455614661) (lf 1153003977374351372) (lf 114912455614661) (lf 114912455614661)) (lf 140203773485231) (lf 100066498052150)) (node (node (lf 10551960982613777399822) (lf 1135006073419169844) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1008921229187940496) (lf 129753513033766) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140204310323415) (lf 11677319203)) (node (node (lf 90068884478223274941366282) (lf 123156980039726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1826911) (lf 3449251) (lf 1117010363385823299))) (node (node (node (lf 11208417415) (lf 105562780581952) (lf 11208417415) (lf 11208417415)) (node (lf 8523341871) (lf 14362001486) (lf 8523341871) (lf 8523341871)) (lf 16040927463) (lf 3408225)) (node (node (lf 29139004465171) (lf 6715425577628246376478) (lf 29139004465171) (lf 29139004465171)) (node (lf 15772262603) (lf 1153029266276384782) (lf 15772262603) (lf 15772262603)) (lf 68727597867061) (lf 139651064135806)) (node (node (lf 303139) (lf 123156577386574) (lf 303139) (lf 303139)) (node (lf 1531287650685304852) (lf 108864805060676) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 136905775554793) (lf 900827140072210486)) (node (node (lf 7449468967) (lf 112162266251316) (lf 7449468967) (lf 7449468967)) (lf 1843297) (lf 3195157) (lf 17047249022)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954849992085504030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11363716797751741530132) (lf 7527172407557188288576) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 942187) (lf 3309861)) (node (node (lf 13624270987) (lf 1135023663994601556) (lf 13624270987) (lf 13624270987)) (node (lf 117111478853765) (lf 891787501265010696) (lf 117111478853765) (lf 117111478853765)) (lf 1117020816129425576) (lf 3211639)) (node (node (lf 47832447049751) (lf 9371810767442782191646) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707854109071898132676) (lf 1153030366324899862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 134705544077493) (lf 963877533244899358)) (node (node (lf 8412526037914533249156) (lf 7527136367765052981292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 135804653068487) (lf 135253218738246) (lf 135804653068487) (lf 135804653068487)) (lf 115457101795695841518534718) (lf 109956397858851))) (node (node (node (lf 4630618117) (lf 11543904300) (lf 4630618117) (lf 4630618117)) (node (lf 135252212498582) (lf 117660629778496) (lf 135252212498582) (lf 135252212498582)) (lf 1597603) (lf 3359035)) (node (node (lf 7527046286980775231620) (lf 94568469331996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1646665) (lf 7674737322161552801800) (lf 1646665) (lf 1646665)) (lf 13429720636300764741676) (lf 3441023)) (node (node (lf 1220745) (lf 138549069316126) (lf 1220745) (lf 1220745)) (node (lf 44535523156041) (lf 127554355527716) (lf 44535523156041) (lf 44535523156041)) (lf 140204444672243) (lf 1597608)) (node (node (lf 8486322024707295297670) (lf 105564793733166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728715) (lf 134156257230956) (lf 1728715) (lf 1728715)) (lf 1157564759124410560) (lf 1597518))) (node (node (node (lf 1543626759) (lf 1144013271063314484) (lf 1543626759) (lf 1543626759)) (node (lf 2072757) (lf 123158724870216) (lf 2072757) (lf 2072757)) (lf 15906676933) (lf 3457359)) (node (node (lf 114908697059465) (lf 139648446742556) (lf 114908697059465) (lf 114908697059465)) (node (lf 128107132035269) (lf 1153012773467504652) (lf 128107132035269) (lf 128107132035269)) (lf 139654017663150) (lf 10939924558)) (node (node (lf 122056462221454) (lf 954863187835650102) (lf 122056462221454) (lf 122056462221454)) (node (lf 14430150867) (lf 1153052357631524902) (lf 14430150867) (lf 14430150867)) (lf 9372063017957968363734) (lf 819754092724666420)) (node (node (lf 7315234859) (lf 9298276001523035996206) (lf 7315234859) (lf 7315234859)) (lf 6510338079) (lf 3383707) (lf 1144031966183538774))) (node (node (node (lf 1188989884648439812) (lf 1135012668878323776) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1597507) (lf 16643981390) (lf 1597507) (lf 1597507)) (lf 16577847527) (lf 3514795)) (node (node (lf 46732801187861) (lf 7896017198347805163550) (lf 46732801187861) (lf 46732801187861)) (node (lf 1679437) (lf 17181032462) (lf 1679437) (lf 1679437)) (lf 112434676557187077582389300) (lf 878301993364799516)) (node (node (lf 1351843) (lf 14228455508) (lf 1351843) (lf 1351843)) (node (lf 121510330671253) (lf 9002947964452679057476) (lf 121510330671253) (lf 121510330671253)) (lf 1153058410315284712) (lf 12215148598)) (node (node (lf 15973343398) (lf 123157382692916) (lf 15973343398) (lf 15973343398)) (lf 193520556818512) (lf 3326231) (lf 92369446895644)))) (node (node (node (node (lf 1138823) (lf 1144001176435408926) (lf 1138823) (lf 1138823)) (node (lf 31339772796967) (lf 9298059838636526469184) (lf 31339772796967) (lf 31339772796967)) (lf 1892581) (lf 3260711)) (node (node (lf 42333143932939) (lf 16644178040) (lf 42333143932939) (lf 42333143932939)) (node (lf 8412634141899923931268) (lf 1098953084124430344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1117020815994978472) (lf 3424633)) (node (node (lf 14429642899) (lf 963857187447881758) (lf 14429642899) (lf 14429642899)) (node (lf 8707854107422429315212) (lf 91270471270436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298262528114529304756) (lf 1135014319085289502)) (node (node (lf 10847144912193109418018) (lf 105564659515436) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 999917328870719638) (lf 127557308317776) (lf 999917328870719638) (lf 999917328870719638)) (lf 140754603131118) (lf 1008916280780783688))) (node (node (node (lf 9463472261) (lf 1116988374764159022) (lf 9463472261) (lf 9463472261)) (node (lf 66524816023605) (lf 138551351017536) (lf 66524816023605) (lf 66524816023605)) (lf 7047258149) (lf 3408193)) (node (node (lf 43433863667727) (lf 9371765730346996776988) (lf 43433863667727) (lf 43433863667727)) (node (lf 57729796874311) (lf 1153035862943596552) (lf 57729796874311) (lf 57729796874311)) (lf 139104127393965) (lf 107213926793251)) (node (node (lf 221195) (lf 1135001675372658732) (lf 221195) (lf 221195)) (node (lf 1513254010252525640) (lf 135250937036836) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 140204444672215) (lf 139649252048963)) (node (node (lf 128104447385737) (lf 7822320302841473335342) (lf 128104447385737) (lf 128104447385737)) (node (lf 16980386013) (lf 17181818990) (lf 16980386013) (lf 16980386013)) (lf 1157563659344150720) (lf 963886874261880899))) (node (node (node (lf 4765048839) (lf 100065222443062) (lf 4765048839) (lf 4765048839)) (node (lf 1135012671294636188) (lf 954875276826361932) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 7449944167) (lf 3424597)) (node (node (lf 14026940557) (lf 774706002561171486) (lf 14026940557) (lf 14026940557)) (node (lf 936859236700815496) (lf 114358605185036) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577896691) (lf 123156242235488)) (node (node (lf 1843359) (lf 900825489865244736) (lf 1843359) (lf 1843359)) (node (lf 14430134419) (lf 13288128568) (lf 14430134419) (lf 14430134419)) (lf 9372063017957162926262) (lf 900827139937992756)) (node (node (lf 7315234829) (lf 7822284277342989189172) (lf 7315234829) (lf 7315234829)) (lf 6375989279) (lf 3293449) (lf 15033983072))) (node (node (node (lf 9731907717) (lf 112159850348620) (lf 9731907717) (lf 9731907717)) (node (lf 680003) (lf 136353669906516) (lf 680003) (lf 680003)) (lf 16577781927) (lf 3342691)) (node (node (lf 117110136283283) (lf 9297969747952281223198) (lf 117110136283283) (lf 117110136283283)) (node (lf 59928820162573) (lf 107762072190996) (lf 59928820162573) (lf 59928820162573)) (lf 139104933028083) (lf 10940022812)) (node (node (lf 55528894341157) (lf 1135030262674980960) (lf 55528894341157) (lf 55528894341157)) (node (lf 1098999269653364884) (lf 130855037943876) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140754200461544) (lf 1135007169977434147)) (node (node (lf 4362461229) (lf 139650057355316) (lf 4362461229) (lf 4362461229)) (lf 17248821471) (lf 3473693) (lf 864776900026302492)))) (node (node (node (node (lf 1597587) (lf 123156577779808) (lf 1597587) (lf 1597587)) (node (lf 65424767508519) (lf 9298077853035035983936) (lf 65424767508519) (lf 65424767508519)) (lf 1876131) (lf 3195187)) (node (node (lf 95117487743115) (lf 1144050654458658936) (lf 95117487743115) (lf 95117487743115)) (node (lf 47834058006599) (lf 2097275) (lf 47834058006599) (lf 47834058006599)) (lf 15906726091) (lf 3375485)) (node (node (lf 12282159239) (lf 1144001175227056158) (lf 12282159239) (lf 12282159239)) (node (lf 61028331806735) (lf 107763145932836) (lf 61028331806735) (lf 61028331806735)) (lf 69827109511223) (lf 98967321337908)) (node (node (lf 96218610196615) (lf 116559775957036) (lf 96218610196615) (lf 96218610196615)) (node (lf 9076798001593970114710) (lf 135253889826896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304359002361) (lf 1135017070347386952))) (node (node (node (lf 13221601413) (lf 900818891184865332) (lf 13221601413) (lf 13221601413)) (node (lf 516123) (lf 112163608428616) (lf 516123) (lf 516123)) (lf 7852564549) (lf 3227973)) (node (node (lf 96217938911371) (lf 109961632350236) (lf 96217938911371) (lf 96217938911371)) (node (lf 44535120437257) (lf 135249057988616) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413527748780) (lf 11275624592)) (node (node (lf 10537312397) (lf 1135002774884286510) (lf 10537312397) (lf 10537312397)) (node (lf 1008921229187940496) (lf 1153029267886997542) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 136905775308983) (lf 954857684640038947)) (node (node (lf 127554691580040) (lf 11677581358) (lf 127554691580040) (lf 127554691580040)) (lf 16980353229) (lf 3227907) (lf 1117009263874179139))) (node (node (node (lf 13355786375) (lf 1135007171320184886) (lf 13355786375) (lf 13355786375)) (node (lf 8523358271) (lf 123158993305676) (lf 8523358271) (lf 8523358271)) (lf 7449927719) (lf 3359067)) (node (node (lf 3422740499) (lf 9297933719155262193694) (lf 3422740499) (lf 3422740499)) (node (lf 5302231115) (lf 1153055654421626892) (lf 5302231115) (lf 5302231115)) (lf 2007157) (lf 1597584)) (node (node (lf 1581201) (lf 13423149128) (lf 1581201) (lf 1581201)) (node (lf 64327135158293) (lf 15838576696) (lf 64327135158293) (lf 64327135158293)) (lf 66528440295481) (lf 13087703092)) (node (node (lf 1433647) (lf 7527172400960118521908) (lf 1433647) (lf 1433647)) (lf 17114587351) (lf 3244301) (lf 16912449603))) (node (node (node (lf 13490069641) (lf 1144026465202847820) (lf 13490069641) (lf 13490069641)) (node (lf 1728707) (lf 9371954913417183887446) (lf 1728707) (lf 1728707)) (lf 13282196222757368004680) (lf 3195245)) (node (node (lf 14295408773) (lf 8264961087021922041886) (lf 14295408773) (lf 14295408773)) (node (lf 130305886871749) (lf 17181081620) (lf 130305886871749) (lf 130305886871749)) (lf 134706483601589) (lf 1144021518205829148)) (node (node (lf 99517413531813) (lf 17047027838) (lf 99517413531813) (lf 99517413531813)) (node (lf 1761367) (lf 1153049061109858372) (lf 1761367) (lf 1761367)) (lf 1711436586065756268) (lf 954870336271843392)) (node (node (lf 31339638579221) (lf 109963377180726) (lf 31339638579221) (lf 31339638579221)) (lf 17248821457) (lf 3408159) (lf 954848892573876252))))) (node (node (node (node (node (lf 548871) (lf 819742003264143390) (lf 548871) (lf 548871)) (node (lf 64324987297813) (lf 9371954895824997842998) (lf 64324987297813) (lf 64324987297813)) (lf 827427) (lf 3195173)) (node (node (lf 1006739467) (lf 139647641436238) (lf 1006739467) (lf 1006739467)) (node (lf 97926681115943859833552900) (lf 138555109113976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 128108474212521) (lf 3482023)) (node (node (lf 30238650327059) (lf 105563719991326) (lf 30238650327059) (lf 30238650327059)) (node (lf 130306960662733) (lf 8560027923010472411158) (lf 130306960662733) (lf 130306960662733)) (lf 136905641074869) (lf 89620801503262)) (node (node (lf 6641602578041397330052) (lf 98967589650476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12618104422856248672326) (lf 127556637229126) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2089087) (lf 13087801408))) (node (node (node (lf 4630585349) (lf 864785696119324716) (lf 4630585349) (lf 4630585349)) (node (lf 12282282134) (lf 116561118134336) (lf 12282282134) (lf 12282282134)) (lf 1990891) (lf 3178809)) (node (node (lf 112711552868493) (lf 1008898685977493532) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035937878814244998) (lf 7674728314962298044424) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 68726792429645) (lf 3359103)) (node (node (lf 7896026205551422750854) (lf 123155906297886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100948774286038799349235726) (lf 9076689887159191650340) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826975031351) (lf 117660831776854)) (node (node (lf 127005875364007) (lf 98967723868206) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810635) (lf 129757942218856) (lf 1810635) (lf 1810635)) (lf 141304358772929) (lf 1117004870861127756))) (node (node (node (lf 1543577607) (lf 12080775220) (lf 1543577607) (lf 1543577607)) (node (lf 2072769) (lf 9298113886230101524552) (lf 2072769) (lf 2072769)) (lf 15638241477) (lf 3293515)) (node (node (lf 783713206245908614) (lf 123155772080156) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128106595147973) (lf 7305649320498383061004) (lf 128106595147973) (lf 128106595147973)) (lf 140203773452463) (lf 100065222352950)) (node (node (lf 86441664369572064459407374) (lf 1144013272673927220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728595) (lf 134151559610406) (lf 1728595) (lf 1728595)) (lf 140204310323383) (lf 11678277678)) (node (node (lf 1417261) (lf 136351119769646) (lf 1417261) (lf 1417261)) (lf 6510338135) (lf 3482023) (lf 1117010368419266646))) (node (node (node (lf 13355901063) (lf 954868683783176256) (lf 13355901063) (lf 13355901063)) (node (lf 8523341855) (lf 1144031961552699470) (lf 8523341855) (lf 8523341855)) (lf 16577798375) (lf 3440993)) (node (node (lf 46731190509587) (lf 7527082316872943042590) (lf 46731190509587) (lf 46731190509587)) (node (lf 13758980235) (lf 108861181181966) (lf 13758980235) (lf 13758980235)) (lf 66528305913909) (lf 878288799225069596)) (node (node (lf 319523) (lf 1376334) (lf 319523) (lf 319523)) (node (lf 134704470319301) (lf 1153030369411907652) (lf 134704470319301) (lf 134704470319301)) (lf 141303956300009) (lf 954863182198366262)) (node (node (lf 7449468943) (lf 1008905279020580916) (lf 7449468943) (lf 7449468943)) (lf 193520556818512) (lf 3277077) (lf 1144050657881211000)))) (node (node (node (node (lf 1106053) (lf 10604380190) (lf 1106053) (lf 1106053)) (node (lf 16443154597) (lf 900825483825446976) (lf 16443154597) (lf 16443154597)) (lf 876579) (lf 3162407)) (node (node (lf 111060205011083) (lf 1144030863249358932) (lf 111060205011083) (lf 111060205011083)) (node (lf 125908377247941) (lf 9127026696) (lf 125908377247941) (lf 125908377247941)) (lf 1049465172316979368) (lf 3252619)) (node (node (lf 10256777044238822162438) (lf 109961766567966) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8117504253868195217548) (lf 114359276273686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298276040563618513108) (lf 10603749406)) (node (node (lf 8412526040113556504708) (lf 864785691690139692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 135804653068439) (lf 17181491270) (lf 135804653068439) (lf 135804653068439)) (lf 141304358953199) (lf 109964249645128))) (node (node (node (lf 2483200005) (lf 1116987275252531244) (lf 2483200005) (lf 2483200005)) (node (lf 35737953558581) (lf 9298122889031309770816) (lf 35737953558581) (lf 35737953558581)) (lf 8929278100447367282850) (lf 3391803)) (node (node (lf 7527046286980976582788) (lf 95667980976156) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 44535120453701) (lf 108860778528776) (lf 44535120453701) (lf 44535120453701)) (lf 139104127639757) (lf 3473791)) (node (node (lf 10067542152) (lf 139648580960286) (lf 10067542152) (lf 10067542152)) (node (lf 53331750412365) (lf 129753378816036) (lf 53331750412365) (lf 53331750412365)) (lf 136905775538391) (lf 136350717116483)) (node (node (lf 92919941079177) (lf 9150449847353957941294) (lf 92919941079177) (lf 92919941079177)) (node (lf 122060556353738) (lf 135255768875116) (lf 122060556353738) (lf 122060556353738)) (lf 9482770506747171569856) (lf 136352529055822))) (node (node (node (lf 2617368583) (lf 864791193677463606) (lf 2617368583) (lf 2617368583)) (node (lf 1417373) (lf 136352864600136) (lf 1417373) (lf 1417373)) (lf 16443547845) (lf 3211601)) (node (node (lf 14026940559) (lf 11275583518) (lf 14026940559) (lf 14026940559)) (node (lf 114912455598217) (lf 107761535320076) (lf 114912455598217) (lf 114912455598217)) (lf 139654017630382) (lf 13087408206)) (node (node (lf 1302685) (lf 1008906383364194358) (lf 1302685) (lf 1302685)) (node (lf 16309199059) (lf 1153055656166457382) (lf 16309199059) (lf 16309199059)) (lf 9372063017957968363702) (lf 864790088998453300)) (node (node (lf 59926403964941) (lf 8264961099116549947444) (lf 59926403964941) (lf 59926403964941)) (lf 8523604055) (lf 3178761) (lf 15033172003))) (node (node (node (lf 9731907719) (lf 1144019868133081152) (lf 9731907719) (lf 9731907719)) (node (lf 565315) (lf 16912449614) (lf 565315) (lf 565315)) (lf 16040911047) (lf 3539297)) (node (node (lf 10182981059645083369476) (lf 8264952079822667284510) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 59928551710733) (lf 1153052356020912142) (lf 59928551710733) (lf 59928551710733)) (lf 112434676557187077582258228) (lf 900827138327379996)) (node (node (lf 1368227) (lf 1144030864859971668) (lf 1368227) (lf 1368227)) (node (lf 134704470204565) (lf 1153035866970128452) (lf 134704470204565) (lf 134704470204565)) (lf 140754200477940) (lf 13087719478)) (node (node (lf 15973343374) (lf 9371954894725486215220) (lf 15973343374) (lf 15973343374)) (lf 23623114832) (lf 3375389) (lf 783712106733486108)))) (node (node (node (node (lf 1597575) (lf 100066833596470) (lf 1597575) (lf 1597575)) (node (lf 31339772796951) (lf 918839882334961728) (lf 31339772796951) (lf 31339772796951)) (lf 1925349) (lf 3309863)) (node (node (lf 42334217805837) (lf 16912613500) (lf 42334217805837) (lf 42334217805837)) (node (lf 8412670170696942895236) (lf 11006861348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976939) (lf 3449251)) (node (node (lf 10671546503) (lf 10603839518) (lf 10671546503) (lf 10671546503)) (node (lf 8707854109071898083468) (lf 1153012775078117412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298276040562678857908) (lf 1144003926154002462)) (node (node (lf 10847144907794593103878) (lf 9371810775139363586092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1108007568553951382) (lf 129756331606096) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140754603131102) (lf 13423370312))) (node (node (node (lf 11074084997) (lf 1144009972528431150) (lf 11074084997) (lf 11074084997)) (node (lf 1405189058262908980) (lf 139650862661696) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 7852630117) (lf 3506497)) (node (node (lf 9961593105863866925062) (lf 864776895597117468) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 44535120453641) (lf 127552476479496) (lf 44535120453641) (lf 44535120453641)) (lf 1135037413930598572) (lf 107214463729699)) (node (node (lf 1286173) (lf 954858789789138990) (lf 1286173) (lf 1286173)) (node (lf 114912724066449) (lf 17181212708) (lf 114912724066449) (lf 114912724066449)) (lf 140204444672183) (lf 139651064332414)) (node (node (lf 92919873962120) (lf 109962840309806) (lf 92919873962120) (lf 92919873962120)) (node (lf 14832804045) (lf 17181868148) (lf 14832804045) (lf 14832804045)) (lf 3162371) (lf 963886881576763476))) (node (node (node (lf 9597689991) (lf 954863186225037366) (lf 9597689991) (lf 9597689991)) (node (lf 4362592311) (lf 13690847308) (lf 4362592311) (lf 4362592311)) (lf 7047274567) (lf 3539285)) (node (node (lf 14026940553) (lf 7895981169550786134046) (lf 14026940553) (lf 14026940553)) (node (lf 1044945627757707400) (lf 1153035863212032012) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443662547) (lf 123158389719136)) (node (node (lf 1286289) (lf 1008911880922333248) (lf 1286289) (lf 1286289)) (node (lf 16309182611) (lf 140750776483896) (lf 16309182611) (lf 16309182611)) (lf 9372058511608756486326) (lf 963869282075697204)) (node (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (lf 8523603999) (lf 3326217) (lf 1144037461594194016))) (node (node (node (lf 11342520453) (lf 13691387980) (lf 11342520453) (lf 11342520453)) (node (lf 1614019) (lf 138552693194836) (lf 1614019) (lf 1614019)) (lf 15503777959) (lf 3178857)) (node (node (lf 12147990677) (lf 9371756724247253647390) (lf 12147990677) (lf 12147990677)) (node (lf 59928551661581) (lf 108861583835156) (lf 59928551661581) (lf 59928551661581)) (lf 136905641320661) (lf 10469531676)) (node (node (lf 10773348927599370608674) (lf 1144037461929738336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1098995421161226388) (lf 134153572876356) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1024123) (lf 1144021519950659638)) (node (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (lf 141302345474257) (lf 3490077) (lf 900805697045331996)))) (node (node (node (node (lf 7158066364012550996100) (lf 1376400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424767508503) (lf 9371864829330008408128) (lf 65424767508503) (lf 65424767508503)) (lf 1925351) (lf 3391797)) (node (node (lf 112709673787531) (lf 1144052853481914492) (lf 112709673787531) (lf 112709673787531)) (node (lf 98531217785703672605851654) (lf 1152998479547695112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943819) (lf 3391869)) (node (node (lf 14429642887) (lf 116558836432926) (lf 14429642887) (lf 14429642887)) (node (lf 61028197556295) (lf 1153029267752779812) (lf 61028197556295) (lf 61028197556295)) (lf 66528440148023) (lf 107214464679988)) (node (node (lf 127005338443943) (lf 9298122878036193493036) (lf 127005338443943) (lf 127005338443943)) (node (lf 778323) (lf 17181573200) (lf 778323) (lf 778323)) (lf 141304359002337) (lf 1144024269602144328))) (node (node (node (lf 13221666949) (lf 918833289694380084) (lf 13221666949) (lf 13221666949)) (node (lf 1007679) (lf 9298077857433082495048) (lf 1007679) (lf 1007679)) (lf 7852564517) (lf 3293509)) (node (node (lf 96217938911367) (lf 112160655638556) (lf 96217938911367) (lf 96217938911367)) (node (lf 57729259970569) (lf 17180983304) (lf 57729259970569) (lf 57729259970569)) (lf 1957999) (lf 13087604880)) (node (node (lf 1302559) (lf 1008905283852566580) (lf 1302559) (lf 1302559)) (node (lf 114912656949392) (lf 108862791794726) (lf 114912656949392) (lf 114912656949392)) (lf 140204310421719) (lf 11544059948)) (node (node (lf 127554691563656) (lf 116559910174766) (lf 127554691563656) (lf 127554691563656)) (lf 14832738461) (lf 3260675) (lf 1135023667417153620))) (node (node (node (lf 10134610055) (lf 1144014370574942262) (lf 10134610055) (lf 10134610055)) (node (lf 4228309023) (lf 136353133035596) (lf 4228309023) (lf 4228309023)) (lf 7986798663) (lf 3391835)) (node (node (lf 14161207443) (lf 7084333437505344225310) (lf 14161207443) (lf 14161207443)) (node (lf 7181295691) (lf 90169483231246) (lf 7181295691) (lf 7181295691)) (lf 68727329415253) (lf 136349106503747)) (node (node (lf 1843345) (lf 1117002670025932872) (lf 1843345) (lf 1843345)) (node (lf 64327135043605) (lf 15972810808) (lf 64327135043605) (lf 64327135043605)) (lf 66528306077753) (lf 1135006070465789987)) (node (node (lf 3154468903) (lf 900818886755680308) (lf 3154468903) (lf 3154468903)) (lf 14967038111) (lf 3293453) (lf 16913031292))) (node (node (node (lf 110512261177481) (lf 116557896908878) (lf 110512261177481) (lf 110512261177481)) (node (lf 1613893) (lf 138552827412566) (lf 1613893) (lf 1613893)) (lf 136904835915977) (lf 3244397)) (node (node (lf 14295670933) (lf 100066161770526) (lf 14295670933) (lf 14295670933)) (node (lf 112713566560397) (lf 6125057705276382412822) (lf 112713566560397) (lf 112713566560397)) (lf 139104933028069) (lf 878296495940796446)) (node (node (lf 95119098552453) (lf 1144052855092527228) (lf 95119098552453) (lf 95119098552453)) (node (lf 65426781003847) (lf 1153055658179723332) (lf 65426781003847) (lf 65426781003847)) (lf 208915598884980) (lf 963875879145463872)) (node (node (lf 64324987412501) (lf 112162400469046) (lf 64324987412501) (lf 64324987412501)) (lf 1153045214564942032) (lf 3440927) (lf 10470162460))))) (node (node (node (node (node (lf 155659) (lf 918821195066474526) (lf 155659) (lf 155659)) (node (lf 11363446580124630417428) (lf 138550679928886) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 942183) (lf 3227941)) (node (node (lf 5033287691) (lf 14228258900) (lf 5033287691) (lf 5033287691)) (node (lf 117111747322053) (lf 139654620758136) (lf 117111747322053) (lf 117111747322053)) (lf 136904835670185) (lf 3195253)) (node (node (lf 47830836371475) (lf 9150449838557864919070) (lf 47830836371475) (lf 47830836371475)) (node (lf 130306960629957) (lf 9076536757075279380502) (lf 130306960629957) (lf 130306960629957)) (lf 139104664461525) (lf 107212987547678)) (node (node (lf 8412526040113757855906) (lf 7084369473998944649260) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12617996332616565440534) (lf 130855172161606) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 14093884496544902398014) (lf 1135014321366990912))) (node (node (node (lf 1409392645) (lf 918828891647868972) (lf 1409392645) (lf 1409392645)) (node (lf 16510279846) (lf 9150539929242110165056) (lf 16510279846) (lf 16510279846)) (lf 1925315) (lf 3211577)) (node (node (lf 6346382602072256233604) (lf 11275567132) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8486466154191170060422) (lf 107761266884616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792429613) (lf 3383707)) (node (node (lf 1237141) (lf 9371954882630858309662) (lf 1237141) (lf 1237141)) (node (lf 100949364644899552838074382) (lf 1153030367264423972) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 113039213253971786519593014) (lf 123158389915744)) (node (node (lf 8486285992611741450374) (lf 100067235512366) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1827027) (lf 130857453863016) (lf 1827027) (lf 1827027)) (lf 141304224751841) (lf 116561319460942))) (node (node (node (lf 2617319431) (lf 1116991673299042356) (lf 2617319431) (lf 2617319431)) (node (lf 1482925) (lf 117661166649416) (lf 1482925) (lf 1482925)) (lf 15638241445) (lf 3457357)) (node (node (lf 783713206178758790) (lf 136349911810076) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 110514274869385) (lf 90169349013516) (lf 110514274869385) (lf 110514274869385)) (lf 139654017663206) (lf 107214598701110)) (node (node (lf 10671546511) (lf 900819992307105846) (lf 10671546511) (lf 10671546511)) (node (lf 5839167571) (lf 17181229094) (lf 5839167571) (lf 5839167571)) (lf 140204310192311) (lf 13087653934)) (node (node (lf 3020251173) (lf 138550143057966) (lf 3020251173) (lf 3020251173)) (lf 6510338127) (lf 3514795) (lf 1135024766928781398))) (node (node (node (lf 13356032135) (lf 12886081600) (lf 13356032135) (lf 13356032135)) (node (lf 1581121) (lf 15033172046) (lf 1581121) (lf 1581121)) (lf 15638257863) (lf 3473761)) (node (node (lf 29139004465157) (lf 810734799580200990) (lf 29139004465157) (lf 29139004465157)) (node (lf 15772246155) (lf 114358739402766) (lf 15772246155) (lf 15772246155)) (lf 68727329169461) (lf 107213659275292)) (node (node (lf 352291) (lf 136350717116494) (lf 352291) (lf 352291)) (node (lf 117112149942421) (lf 114362363281476) (lf 117112149942421) (lf 117112149942421)) (lf 141303956283625) (lf 954870335600754742)) (node (node (lf 131403384938639) (lf 12080234548) (lf 131403384938639) (lf 131403384938639)) (lf 193520556818512) (lf 3211543) (lf 1144052852273938467)))) (node (node (node (node (lf 1138821) (lf 1116979578671136798) (lf 1138821) (lf 1138821)) (node (lf 134152566636692) (lf 109964048269376) (lf 134152566636692) (lf 134152566636692)) (lf 942147) (lf 3211559)) (node (node (lf 1155085) (lf 14362476630) (lf 1155085) (lf 1155085)) (node (lf 117111747289221) (lf 9127813128) (lf 117111747289221) (lf 117111747289221)) (lf 9150634525732254580904) (lf 3277175)) (node (node (lf 10671546515) (lf 112160789856286) (lf 10671546515) (lf 10671546515)) (node (lf 8707800064226900869260) (lf 17181098006) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298276040563618513076) (lf 13087522846)) (node (node (lf 1368103) (lf 7822284272944942678060) (lf 1368103) (lf 1368103)) (node (lf 135804116066455) (lf 1153052359779008582) (lf 135804116066455) (lf 135804116066455)) (lf 141304358887647) (lf 954873085252239432))) (node (node (node (lf 4630683653) (lf 1144008873016803372) (lf 4630683653) (lf 4630683653)) (node (lf 66524279136309) (lf 123158187999296) (lf 66524279136309) (lf 66524279136309)) (lf 1876069) (lf 3350935)) (node (node (lf 1171471) (lf 98966515908636) (lf 1171471) (lf 1171471)) (node (lf 57729259987013) (lf 114358336749576) (lf 57729259987013) (lf 57729259987013)) (lf 130307900154029) (lf 3506559)) (node (node (lf 237595) (lf 1008900885806055468) (lf 237595) (lf 237595)) (node (lf 53331750412361) (lf 130852890460196) (lf 53331750412361) (lf 53331750412361)) (lf 136905775538359) (lf 138549740724348)) (node (node (lf 128104447402149) (lf 9298023799943902789678) (lf 128104447402149) (lf 128104447402149)) (node (lf 15101305045) (lf 17181802604) (lf 15101305045) (lf 15101305045)) (lf 1157564759124213952) (lf 138546787237923))) (node (node (node (lf 4764852231) (lf 900819990696493110) (lf 4764852231) (lf 4764852231)) (node (lf 2072749) (lf 138551887888456) (lf 2072749) (lf 2072749)) (lf 16443547813) (lf 3277139)) (node (node (lf 9731940489) (lf 6715389548831227346974) (lf 9731940489) (lf 9731940489)) (node (lf 128106595131529) (lf 108861046964236) (lf 128106595131529) (lf 128106595131529)) (lf 7986913395) (lf 116561319952468)) (node (node (lf 1302673) (lf 12215189558) (lf 1302673) (lf 1302673)) (node (lf 14295916691) (lf 1153056755678101542) (lf 14295916691) (lf 14295916691)) (lf 9372063017957968232630) (lf 878307492533633076)) (node (node (lf 3020201997) (lf 100067638165556) (lf 3020201997) (lf 3020201997)) (lf 6376054815) (lf 3211529) (lf 15033720928))) (node (node (node (lf 11342520455) (lf 109960827093064) (lf 11342520455) (lf 11342520455)) (node (lf 581699) (lf 17046683726) (lf 581699) (lf 581699)) (lf 16040911015) (lf 3228003)) (node (node (lf 12147925139) (lf 98966650126366) (lf 12147925139) (lf 12147925139)) (node (lf 59928820162629) (lf 7305649324896429572116) (lf 59928820162629) (lf 59928820162629)) (lf 112434528969722038816768052) (lf 954870333855924252)) (node (node (lf 1351717) (lf 14362673238) (lf 1351717) (lf 1351717)) (node (lf 1098999269653364932) (lf 127556503011396) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905708437736) (lf 1116992771199623222)) (node (node (lf 130853629116558) (lf 136351522422836) (lf 130853629116558) (lf 130853629116558)) (lf 141302345490641) (lf 3391773) (lf 810733704497758236)))) (node (node (node (node (lf 1204363) (lf 109962438246472) (lf 1204363) (lf 1204363)) (node (lf 34638441930791) (lf 7822338327135587500096) (lf 34638441930791) (lf 34638441930791)) (lf 1990885) (lf 3326247)) (node (node (lf 9887797121270128132100) (lf 17046831230) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8412670172895966150788) (lf 1062963869524000848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449960523) (lf 3187075)) (node (node (lf 12282224791) (lf 1116979577060179998) (lf 12282224791) (lf 12282224791)) (node (lf 61028331806795) (lf 11006312484) (lf 61028331806795) (lf 61028331806795)) (lf 2023543) (lf 1144021518340046878)) (node (node (lf 10847144912192639614982) (lf 112161729380396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1108003719927611542) (lf 130855843250256) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140754603065566) (lf 1117002671837872200))) (node (node (node (lf 13221568645) (lf 819754097892048948) (lf 13221568645) (lf 13221568645)) (node (lf 1405189058732695604) (lf 9298276011418640646208) (lf 1405189058732695604) (lf 1405189058732695604)) (lf 7315693637) (lf 3522881)) (node (node (lf 96216999387275) (lf 105563585773596) (lf 96216999387275) (lf 96216999387275)) (node (lf 57729259986953) (lf 130851011411976) (lf 57729259986953) (lf 57729259986953)) (lf 1067481769849749676) (lf 107212853870620)) (node (node (lf 156132597514260) (lf 1008901985317683246) (lf 156132597514260) (lf 156132597514260)) (node (lf 123709085524113) (lf 11140530214) (lf 123709085524113) (lf 123709085524113)) (lf 136905775440087) (lf 878307491996762156)) (node (node (lf 127554691580068) (lf 112161863598126) (lf 127554691580068) (lf 127554691580068)) (node (lf 16980353237) (lf 17181884534) (lf 16980353237) (lf 16980353237)) (lf 3195139) (lf 14227767331))) (node (node (node (lf 10134560903) (lf 12214992950) (lf 10134560903) (lf 10134560903)) (node (lf 4362592303) (lf 1135019264605536332) (lf 4362592303) (lf 4362592303)) (lf 7047274535) (lf 3359063)) (node (node (lf 936828446616682632) (lf 94568603549726) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1044949476249747592) (lf 17181016076) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16577880275) (lf 1335440)) (node (node (lf 1581213) (lf 12886278208) (lf 1581213) (lf 1581213)) (node (lf 1744981) (lf 13959299128) (lf 1744981) (lf 1744981)) (lf 2039929) (lf 12080930868)) (node (node (lf 15906218149) (lf 9150449850652492824628) (lf 15906218149) (lf 15906218149)) (lf 15101321431) (lf 3178765) (lf 16643981379))) (node (node (node (lf 13490004101) (lf 1117004867438575692) (lf 13490004101) (lf 13490004101)) (node (lf 1630403) (lf 139652204838996) (lf 1630403) (lf 1630403)) (lf 1908841) (lf 3211625)) (node (node (lf 14295474325) (lf 819741998834958366) (lf 14295474325) (lf 14295474325)) (node (lf 12248998395249496195084) (lf 114359142055956) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 136905641320629) (lf 13087506460)) (node (node (lf 10773348923200854310916) (lf 16644374648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9003002017000365523092) (lf 135253084520516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040507) (lf 105558351282211)) (node (node (lf 92487031301390908245950482) (lf 9298023804341949300790) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 15101305041) (lf 3522845) (lf 918820095554846748)))) (node (node (node (node (lf 1089541) (lf 136350717313144) (lf 1089541) (lf 1089541)) (node (lf 65424633258007) (lf 12885540928) (lf 65424633258007) (lf 65424633258007)) (lf 1990887) (lf 3424565)) (node (node (lf 112711552835723) (lf 86871887822876) (lf 112711552835723) (lf 112711552835723)) (node (lf 118210990497927) (lf 81372987424776) (lf 118210990497927) (lf 118210990497927)) (lf 130857723322570) (lf 3416479)) (node (node (lf 14429905047) (lf 9298113863140357341214) (lf 14429905047) (lf 14429905047)) (node (lf 43435743043599) (lf 108862657576996) (lf 43435743043599) (lf 43435743043599)) (lf 69826975260759) (lf 100066832965686)) (node (node (lf 100616656707719) (lf 123156845821996) (lf 100616656707719) (lf 100616656707719)) (node (lf 12765696389844098957338) (lf 1153049061915164752) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 141304359002305) (lf 112163272900684))) (node (node (node (lf 13221798021) (lf 98965710815284) (lf 13221798021) (lf 13221798021)) (node (lf 11585104751532353863706) (lf 954873077803106376) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 6778560549) (lf 3342663)) (node (node (lf 711647915559436422) (lf 10469621788) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 57729796874249) (lf 1153049057083326472) (lf 57729796874249) (lf 57729796874249)) (lf 69826438094895) (lf 98966986424372)) (node (node (lf 10551960965571011592206) (lf 12080971828) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 123159329734800) (lf 1153030367398641702) (lf 123159329734800) (lf 123159329734800)) (lf 140204310421687) (lf 13087637548)) (node (node (lf 3020251147) (lf 9298113871936450363438) (lf 3020251147) (lf 3020251147)) (lf 16980353181) (lf 3293443) (lf 1144030862041055299))) (node (node (node (lf 11208351879) (lf 900825488254632000) (lf 11208351879) (lf 11208351879)) (node (lf 8523341879) (lf 14227767374) (lf 8523341879) (lf 8523341879)) (lf 7986798631) (lf 3318163)) (node (node (lf 115458788458643) (lf 95668115193886) (lf 115458788458643) (lf 115458788458643)) (node (lf 5302214667) (lf 1153012773601722382) (lf 5302214667) (lf 5302214667)) (lf 68727329415221) (lf 136352529252472)) (node (node (lf 1843393) (lf 1135017068535447624) (lf 1843393) (lf 1843393)) (node (lf 1531287650685304900) (lf 2097208) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1693419988130267192) (lf 1135014320561684532)) (node (node (lf 7449468971) (lf 109963242962996) (lf 7449468971) (lf 7449468971)) (lf 17114587295) (lf 3162383) (lf 17046683683))) (node (node (node (lf 13490266249) (lf 1179726) (lf 13490266249) (lf 13490266249)) (node (lf 46734412161093) (lf 136354475212896) (lf 46734412161093) (lf 46734412161093)) (lf 136904835915945) (lf 3309933)) (node (node (lf 117110136283269) (lf 9150404802561591132190) (lf 117110136283269) (lf 117110136283269)) (node (lf 121510062301381) (lf 738672806019235862) (lf 121510062301381) (lf 121510062301381)) (lf 139104933028053) (lf 878300893987373086)) (node (node (lf 125905692598437) (lf 95669054717996) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834326425623) (lf 114362497499206) (lf 47834326425623) (lf 47834326425623)) (lf 208915598884972) (lf 12885426211)) (node (node (lf 31339638464533) (lf 12214452278) (lf 31339638464533) (lf 31339638464533)) (lf 843877) (lf 3490079) (lf 1116978479159509020))))))
set_option maxRecDepth 524288 in
private def p19410 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31a230bc1c903f608fa14ecb1f05662caa027c04f053a11840f0863f0c2e0652338c46f034d19be58f82ad163519ae2f2800a88eb11d4153447b88ce0a9a22bc45708f519a60238c5a8cbf014c5f7465d84ea31c232dc21b18a9193e0238c5e8c8f0144627464584ea30ea31cc05318ad05d62ba8c22828704c40a1416382c605d20bcc16302f104e60978138850b09b41424145826205120a0c131028104fe098813e832305940c8419582ca06520c9c1650325162e2bb858a8b0f15dc2c3457f8aea15fa2c4c5770b11180631c86008bef18e42fb462f8cd619a22eac62f0ba916f632f85bc8b7f197c2df45dd8cbe1772321c6850c8d190634286408c3f1a5430f46198d3e186211fc69f047d0e7e353839e8c431a9c31043498d020d22316c6810d1d0b8634682e083871a340e141f78d3207da2ecc6990bb116d634b85b4882319c4208461b8cde10421cfc65b073d186632e839e8693193c1a442e18c860b822dec64505c108fe316823e83ef186c0fb41c38c32070a005c5bd001516ee2dd800a8b6b16d400545bf8b7e002a14ec46100a60c6414e4c4380a6310a61cc27718710a9613b82a48a1f05ac2874177887205da613c3d3184d306e2348c1a834f05b40d342e984f20ba20c6c16b0319062e0b5818a830f05ac0c3418982d6062214bc275052d0a9e13b82a6830b05ac0c2429384ea0a4a631c47118c506ae03381aa980f09d46034c7186060a4a635c10f00390b1e1638c02988f016c601467588da300a184c44b0611185e31786168a53133c1c182210a5111ae2358c6a8bd70f6c2cc4529821a14a462385ea88f7156c420867508f531be1af8c6d8cc6194634f865086d704f40b0436786d60d9a0cbc165032d31ae2c6854a873305941cc4c6988ae3102633c06117e92fce0338bf298cb1734034438987160e22339c617082218bc3394c6384ee01941c782a698c30ed41b94c55808e117c2ac8c54983f0f2460f4c5f8406156462d467b8d3219ea62ec4450362123262dc21b0c1a21022efc6970bbd31360e9843705ea31325f7c22107062fbc621462b8d4e18ac11f4c4182ca310262cc4d30a95315e10c8c428a2b05b428a4c559082133c2948c470c2d0de629d822a86eb0dd41d1837898a714ec1cb429584ea0a52628c4170a9502ae16780aa989f10141ff8219032d0c2613a803b061121060b28840989b12542554c4b828e02fa184c30905250e261c483ac989314ac2164c478c5e1a420d4c16d035102ae222848e802f005c0554c4582ca011c420c45f1081126624c84c8820304ec0804c4382ca11840cb4c4183c2065261fc4cf0a510e660f18194872f0e5c1d3839897ff019c5ff4c3d86960e5261dc4d3089a10b231bc2750c6d174e32f85d2987311c402d82a69863058c61845e18d1a1782150c27705412fbe08686130bd31a042f442a580c20a9228ac06717dd144608c83dd072912ee29a85928973145420b8510882b12ec20a84b89453138c2728a288aa7115423d450f88a206321b3c36707590756269850e82ef058c01481d502ed153e2a7841f0aa51aae11186ab0c471a543114c37869a1362343c6990d0d210610d8196853b09bc14e46898d021a222e6c4cb0b991a7634e884909c2210234ec4e309ca222a302c6050d32173a33ac4cb0ce9194e34a86528b831a742e086938cc60fa22e1c5c30d250a0e1368282986b058c0bb4c3388c6122226ac4d5075930c60ff8433005a05e2306c2350c1a1a5c3124c2f823230b61ee814a815b0f7c2cb40a98152003c0564c2b876a0a1c1864c2987b6151c2ca4c27826209840598142984b141c27c842c984712a42bf45b98cd219ac31a45b7801616e42db42a980ca0aa2610c52b0b2a0e9c26c4c1f87d6162460ec6a50cc10aa613b838f08e20aa260dc447035e12321b4c36506d20eb260cc135182f0f8c0b04c1587e20d02609c5050add304613b82c908ce0a9a607cc050c4d18a63408628981b09d40b5803f00392f7e1a583ac858b0b145ef4c0b981211ea2f1c6990bc530266028676980f114401f82928c7b197c31e4c058d321812061c14701852f7e2338c028bf32f7c2fc42a384ee0a8a601c27705492ffe13b8bfe97fb2ff42fc4c01897a07b22e5c5cb0bf115ee2ba857a97ff11d41524bfd8d4e19825fdc0f101f600725fcc4250a1d2fde1da837097eb09dc1544bf384ee11d415441ab82da11d40d545db8d1a176a324c6a70c91179634085e48cfb1a3433e4bf189a614325f7c47503512fb633086578d4e195a325c5ef0cc517162e2864a8b97172c5f5c66107d52fa65e2866297bf1a9c34d48a197be242c0ab88a097bf05445ef4be78c7a197c3054be587760c4a5f1c48705b12f8630f86950be12f7e0a688b88927104c2a644918922104c2494bdd883e10942634bdb8b8e1a825ecc6a50d352f5e5e28bd48afb15d42be4bd58aea138c2be4bd3979609a25e8c6330bdf1a7c2f7461d8d3e18725e7c27904f60eb25e6c0e109b60dca5e5cbc50c652f260fa82228c6f113414a44cd8c06132e34b860c818b132c20e84cc8187030c00980c48b93172431b4bc786960dca5e2c69f0d392f0e3188bc18d4e17e25dfc6af0bff19ac2ff46a58d4e1a925dec6a50d4e18c22fac3c70796245a2e3c5c70be904de0978136977704c41e5825902812ee652e832d14d5) (ReplayFast.packedGroup 6 0x329e1ea8bc10d4a050410e858699270f241f44c49878a0fa202fc3df0b32045c02f869e8cd70214013866a983b0fa460e85868c470f7c2ca43078a0a188a09dc117044904062988c4880730bec18383ac802f00e409d801702010db601e836c980700346014c35806210fc61a42cb8596324a652c54707350b0e1618c928b9b078410c80430b9a0642651c033010132861c187a899230f540a14bc3978609a2335c66b01d9112e2998390859b112c01b82cd1921327e0e78b28993b05b40da4c9b89e6136264cc04718ca0b1264bc83110ce07cc4154bf997f212d264ac5cf00d1324e2258c9186020a4a647c04500d1323604280969087210c305463d809201a2001c097000601a2141c67f0c7a0a0a645c3cb16f5069e23481a6991309641344c87812a04e2642c1990375320e07e812c9903112c224836e98ff2f4c2bf4c7d87ba14ec091839498f712741d64c79879215dc097861898ef0d2c1b84c7587922bfc60e83e897030b64169846717e92bfe12f8afe96f7050c5b4cbfd07d12ac65b48ab105622e0255fc2bb05722afa15fcb6d15520afc5bd4c7381ea083a604c19b181131c629983db0b2931a60cc822a98bf151c62b4c5d81ee0dc262dc19903d5037e1a980de98af047c1144c5584ca0f542c441c7838e081a600c0af1801313e29a859495ff0f2457f4c4b834608925f7c3cd17dd311e26d857c9877096c2c340a189ce15f204dc0a10135017e02f822a8137026c00e4c398a2e040c1154b0187aa2c02311c0fd06e517f631185fc98471a942c44c0f869e037a604c0b903d119562fb865497df14642c3414587a602cc0a24bd786960e4a593c62f07c92c965df8142964711c41504b21897e162258ccbd70d512c461a5836e960f13842be4b0597b215f2581c5250b0d2c0612f8aff8a36161a57ec471188d061e227818695e3040c28b822895df235c04a889e958f06640f44ac5888e256601a81888e0b206410087048087010c034468188c20652326c0610ce9017e02f864c88a311443404179887a0814034860502f1040601c8100929310cc369447988a200fc14b44538866114c23c86d28d0300fc14a465d80ba1a0201dc445059600ec32e4681819a312a1ccc1af0d010b1622d839880cf019c162481984022062437c4430ace1222421c5d300d10b2623382c8903310f40bc478b85c6127a382cc0f04690b2616482a48da700a40e78c348d97014410c81968aa700c415781791812154a34bc0a5061d1a3e07e8bc68cef044c06f4479980a19dc23c4685981e08da340c4470ce3062c12381888cbf11440c5431588a206220c2c03503090c3e18783a5062919360f3867086670ccc581435586aa037a055c0ab15b911ee33083e8815702ac03d8b2908f60c6443f464587d2178630c86628b7711cc0d3447b965211ec055807b015601fc40c436d86da0a5a23dcb1f00b611ea24cc46d17e911ee18d8bf508da2cba235c0f301bd0d96314800a8443088405a429d806e111414940ab853a02ac067887086670e0c59942fd8632256214ecb2908f62b740558309006604a459480cf0d1e0a74222829505260ed417e833303620164040433396520a7458b812b09321b2c1b2820f06e617841d3834d02be0ff4199856508d50d9614e8365075a1a5c2db86d307be1c142dd449996520a742228b17160604ac24c820f06e60e9c2f0815f07fa0ccc23184890aca08ac2184333962e0a7436586d30aca0cca2f0c685065e0c644218aef04062c8a24cc29d162e0d941d6849907b20fcc2db822b0d022c9a2dbc4650ac6316224cc499053a2c0c2dd86970b6d16ee14e86cb08ca127c32245b795e22ccc32f8b1e8863215c085888e866720fc440823310c508862f085ba81572b7459480ab08f604a4218822102562c0c0258b1f16362b1c578826f063200ac04282f101b20cca23ac3b508af0dc41d5830c88632ca4055847b10de2ca4055847b0252016c61c84750862012c58d8b2b16662c4c2db8b1688632c1457f8b01160e2bf4218804d08ad16de218845688f719bc02d847b16360ae459540ab81562b72199c78b0b6e193419940ab8d1e02ac594886f90de0c6458f486f90de01e44ac481b810a16da369c31b06322c82347c05b054502ae0558adc8443016c23d40ab8442016402d806f00da1a3c22281290d1a02ac594469990320cbc40d40ab82561a6436584650ac602aa365cb1704562c7c340c31916261a0442942218d1e08842348c5c89331b2c19786d284431a3c23d812909320882346c46309190886594844504421856232848c84432c0c1158b1f06322ccc589822112911266347847b006e11141498295025201e4095868d09321852353c54b0d3f0f7c0a54499876a118c34b837307560c440f484988d2f118c22286968d1b2c0c3468b3315e2197e58980d90cbd1a361158ac515de2c4459280d908be1a3230ac4451652185423286970d332c5c107869906321a16578868516611a665778b2116460c6c342c203107d1856581822b0c2a2b1c5998af11626021422e80d90d091a5e2b184888c2b08ac5628aef16422c4404280d9004e116c30a468f96521a3c02d829c8d2b0b94046468f96520a8c14e468d810a1a160138615809a1a1430a8aff04422c62342c04d0c2a1a0610c821b160d18560b286c5032e16fc30a463f809a)) (q (ReplayFast.packedGroup 6 0x1a161da836e885f15942b18481088e11042228483187e368c133842f0aae256c5bc8be712d60a0459a8bb516be139c3424be796f20bac1ab8b35176a2d7c018881917ce0a126d1c961175e2cd45da8b5f095208044988247127d1a163428818987f120c122897886672ccc1998c3e9b430ebc5e34d9f87ca2fa42be4d9d99263074331866d178a17242be855904d1354e2cd8d490c4612b46a94d9b87da16e46ac4c5d895a1e2a5f7c26517dd0ee61dc8c5c87a30f241e84cdb81e2336a590c263164114a6029852898470f2461183e898a7047c6294d998f221d8c3ce8d0f0e05341668281388cef03bc33b492387920f2c1e2892297b72f6c0ba40a78cc60faa009c013001a029a6cbc3ab074a0dca593cb270d5d308e61186609b2b0f2461d4d9384b61732235c34f08d5364604781389b1b36345b782b11709363e6c68aa7055e2ab26c6c2b7057a2d8a33bc3530ced362e08f8224906b20bc41a81f310d930761e48c1c9b130eec18543bd877a0c2a64ec1031b05172e0b58c9c827f0f2c2e5813e8147028c00e4d8787962da409f4d858ca20d7a6c1c3cb16d205026c0c2190e0935fe01a80549afb051c096445388a62ca220fc1190725104e20f84130a1935ee1e5825917fb0fac5fe81429af32f0c0a148d9919e08c446c4b5d966e078c5ae4d77879609645bd4d658c5e0fb21c2c3c50709347e27a8d1e9a930edc6a44ccb84b6096449341c7825e03ac0e38d36988317bc5e281390afe023c6b24be189ca2f8208dc11b034608aa2b5c441089215aa4aac3b9188125364a6893d045a2552600cbcf19960eb20dbc1b7180206d26bac3db0b2d35ce0c08075036935c60fa822384ba088a6b7c3b706dd19ce0888caa84bf042c12f419387ba30f20b2c1650ce6064a6b6ca03197229e26b3cd2f0bf50816102813686230ed41898d6706212f865f08d3685d3022c1744d6b8a6630f26b4c62d0a4d359e14383409acb12840ec4d638a8e30f26b0c51b09d933be12d8cee9abf1ac42c44c0180fe1222530cbc10d4a30021e8c3cd07a229826a0c1370afa03846a04d5d9a6e2f6c05046b18d521ac4661cd2f198534366868a8297c303ac5f04d0d9a1a270a6adc69b0bda04dc0fe857c9ab3096c6abc23304d1355631886a517dd07360e6862a9aa7352c0804d5185560d026a5c3bb1a95353e1e78a7a9a9b13fc2b64d4b896213f42c1420b81d613941054d4989fe160a6a3c487037535160cc8d430bfe1abc62a84bd03d5350e64880af158d350626d8bc68d5704fc0818caa838f17b42f8862b0c3e071a12fc25f0a4a1aac5624bf988922fe202fc53500bd34fe69083ab185534f626d856c9a77140427a8cc4840b08142be4d398a0215ca69bc0eb026d34d63198d3384aa09a2600c265180132e612e8cb896332c645804d31807e197a697c5ef178a04dc2fec2030af9088e08583cf044617f40a04be197c2082a68fc501085913c613d827506dd13b668f8630880313c420084ec998b130c6624d2d84be329c2f64d2b87aa09940a04d2984ca329a648c265192103fe14780ff17ed0dde1da831307560dda693cceb0c6134962238443041d1096212841d0aa1348e1a58d21850e2fda677ccef0b112c9662a826507aa2c92237c34b076a0a1c1b740638352018c0f4421f84be0f54581821f028106a60f681e908de06a25efc3b517bd124e26984930a1933ae1ea826517821a946754d1f8d4a2c0a67bc0f919ed347629a82289a372f2c2be4d19876a0c2a68bc3dd0246052a68ac5470451344e1d083709a23118c6884d0597a209a2625c11b189513661a8852d09ee1362676c26507aa33b462a4aab855e2aaa664c2651a09015e02b8cc89a13023c6844d1188ca1662687c3cf04ca2b140858cec9a1b12fc5334d0b81c204b2684c5c7027134160f481eb015e12f46828c909a0f07b40f4846f00b301640d44d05977e3152681c53b1a03048c11442f385e615fa67fc5470b3133f62828cfb81fa083a67cc5030306083a67bc181041d33d626281eb08e6331a0f8c3df179e10b466a84c503e133ce0cc813a96430f445904cf18332089a677ccc30d6133b65df814099d72c0c578814099d30e8c1d5831299cf03f466d4ce582521a7c0b04ce184b63382600cc5518023242671c57f17b604e2670c69b0d46337e6538cc298d70454635405580aa020266ec12b041d336e0878c0e99b3336409b4cd5817a335266ccbdb0af9335e107831506e9335605d801c99a7060c03f81bc99a3121c2b94cb78f9e1f4c21645eb8a6617aa2a2c3b5050e32dc1b7453f8a8a14fa667cbf505ad333620b84130aa1332e26b842c9993015434f4cc787be1662662c4c5085914fe29f842c97a709545e94cc38b9209a2660c57d197f038426d8374997b09640a14cbb89861e2a65cc10b079e050265bc3ab061532d607e8374995b060c0de4c1f822e08a229cc28706e905e62978539085900b601681788b9b15dc60f4553808e173221fc43f0aa531061a58c5c809b0134620434984e60d220fbc16903ed070e0b381c285c309c417045bd84e216f2581c3d519592b1612f8b028d03014c340436d889a0db218ac03f06290b3e0d98ac4853b0b3c14e450f807e143a659c4c5033a07aa658c26917a2321a657c1e518a932b61328586995706641124b03879a2c0a654c3d90b29) (ReplayFast.packedGroup 6 0x15e4184838d06ce0cd42d987a3012a090c39f438d85f20c04178827704f604e42f7866307d60f0c1e583c5078e0e2e383841f0f510d9e17c830105e209d436f86cd078e0fac33185ef178a04dc2be8b0701c2136c1ba86ce861309d45bc43018602063e1fb818e860309d41778b6c85ff13845b542f985f21e52166c2cd07d10bf612d826885f30ca413a827705e70b4c03d86da85e3109c2108419085232da177c3f307f22f3a166c3c7078a1ea2165c5ef178a0bcc09c42c98f560cb43d1429d8bde2f146608136850701ec169423787ba107a10bc2f105de338a109c5ef178a04dc1ae857c83ab09d413d83af03aa0dc40eec4db01c233620eac27504f6369a0e7c3d9179d065e0ad83408323023c671418f87e22f3a0c6c0d5019e327c569417785561104232806b80061222022c04500d5013e0bb80c908ee0a6406a82d116ce013c17e8ae0809f013c0bbc2b301aa2d9a027c1ad167203545b3804f01922b82035c02300d505961a58d1317ad05262b084490b020752099c331065e2952063c35d0f4d030e3cb851b0ec5026623381ba81071dd43b485190ee101a60f1849502c9019e230804d099a30d202ecacf055e2b32028c895095221d2024c25b1b39011e30a8490808718d431783e8800f08c469940038aca32640038003004306c45a340038aca000c010803b964e2e32010c5650ac636ac1558003000e2c9c6268021059200ec5ff8aa280770aac0128aeb176a2d1c0218c1b0b9e2cd4602881880432df459d8aa916ca306c1648b1d15c6008c021801f8c0a2062003c5570aca158c6d58c990006001c0c782ab16f22ed45ce801f164e2af45c68c630592154c575401f83662cd401888190c06132c00f8c63171a1184340804d03b62bac06580c2803f3604587400785560ca4626896f036606c46318b4716f22ed459a8b0f0062086402888190c06132c1628191176607843268aea800732642b28003000e2d1c0d8806719b9001e2b28003000e33741558c99036636ac2b18bb5171a2cd4100843d003e180c265863902522c3a00fc1630da6074456b8309175d001e2b28563176a001c1558c63161e36ac00b84650aae2cd40b58451180e0d5c010820315f60a8413a852d0716007c2164021843208d431280210996191a003cdab0aca0aac6318b0f0432005c2ab8201087a001c14a8357046a008631386250d0e132c365401f85c60d9a003c01f0e09000e1558003000e000c15584651805001e00380170ac6119414a829305fe0be41b38282800f0e2c5914003807632646d580170ac615942ab8003004206cc166800715b62b445648ad91596080421e81d102c6180c265863902522b0a003c0170556008401b829506ae0a7417582cd193206cc2ab85650ac636ac0018007169a2c545a48201087a0122014c029039e323416585dd07fe182c3694007804232640d98565000e00a459a4007802e0aac0108037052a0a741758c990aae15942b18dab0006011c5da83570aae080440c86090c521a242f286070bb6180c265800702522e42003c053000d011e64c81b30aca2cd2010c5570aca158c00b8dab1932000c01d860d168e011c56b802118ca18342b2803b15ae155c2b180171b5632640018b47008e01a402e82110a6a310c0cb819108b6076c0628b8e80d300845a38047176a0aac2288b351086206202ec60d0aca00ec56b80210aae158c00b8dab1932000c5a385d306020be41758047176a11941ab828f013201a42e785d10bb2178c60286870c52206459a800703f206340e28c8d012e020c09986810c722c3c57581db06ce01740a480c68267011c59f83670b222f742aa80c5071a076c58582190321001e003819507fe101c2774007846a085c10981dd000d02661ab85650ac62ed46d5855715f6011c0108baf00d210d410185cf0d0e13bc2058176800f100411b857503e6025c04c8133000e18ac07685ed026d174e5da82ab0526301c00f8b351032182c2e9801f008e01a2306c56515790b2e0268c8d0bb618420bbc1d30cf612aa016c60d1885000e01d82ab0362306c59a8bb5005a00f414a829305960d5c175817700462064303860b0bb6174c31e802315a2073c0014177840210f454e8ac1009305dc0e786070c1219f434484ef081612aa016cabd171a2bec024802c99330aac30ac0170c292cfe59f8c99171d337655e8b8d056a2e724b7c96f17192e465c88b3f1b022c2a2a9c025168e154c5874c4d957a2de415d8b9c97b3008c3824b27957a0ac45bc496f96f20ab45ce4283978e0a82015c2f500560a0c626494f840207440b146cb89de101c3654515965a2d6c5d58031103111160e88c34850308045ba4017890612044ad8565088a2de44b782811b56158c22385650902120c00b8abd05622c9c4a78b8d18c614545878219168d2c9e2ab8211176a1c1459a40178ac6111c66e801692df005c241844719fa25aa00bc483002e24fa217c3c9164e30ea00bc0170aca10bc1008b5e885f111c59a4017890610bc4ab84450aca120422080171b52145c6d5822d129e14ec29a896f12f60f342be8bd9187536ae2b28b5e802f09441258d49049e352c4ad88a7127e25ac498896101d6025413f8af3002e2b326d4c48312f1369e1d7836e9b4b0d045ce4da385622c6a651c3ab074a0dba61fc871066221d25f3c0131945))) (q (q (ReplayFast.packedGroup 6 0xffc10985ae804b09d413b806b1b1a106421082ab09120a142b2886f053a0a0c2ab818d0022065c2d78579004a080c1588b8b1712133c1658b1f07322cf410d876c840709d413b806b1b1a031c194801116c62ddc5ba84cf05962c6c1cc82bb1672080c10d865b0ece0f141be83e518da0d82165c023103210f410086090d1213aa012c27504ee01ac6c6841908420aac24482850aca21bc14e8557042200945ba82cb17b22c6a165c27516ea106421084890aae00441cc822b0576080c0938af2804b084413a827700d6363420c842105561224142856510de0a742ab8011004a0ac45c58b890e0a2c7c1cc822b167a193c0938af4832f0aac0cb80c685772ddc3348b38853b01ac13b827516a60ac45a8428388520634141428584ea09dc01d421789fe0a72035c2ab084209dc13a806b1b1e085c55a406b84ee2ab4035828505360aec1ff87a685770aac063818d06710a7613a827b1add0a1613a827700762ae414e835d153e0aac20c842104ea09dc6c78ab5091201ac2b28abb04ee2ab41c18127154101ae3e08285084209dc063832915722ab45468a8f053a0634213827b00d60e441e183db098e2adc3e987b906b21eac18e85e107c901ae13a82771b1e2ad41558419084201aa142c41908420aac13a82771b1e2ad4244827b06de0e843e080030721085e437803a832f06340cb421382b60d0a0eac3db05d906360c780c784ee09d40638aa7155a0ab455740c784ee09d4142827704ea2d9c1588b7e80530754063802881a709e413d83ef07ea0eb2063c27704f209d413d82ef12de0fdc1f883ac805f133440c402981a6075401782b9055a085c15d80c704ee09d45568b85036606c43378b3d031a0cbc36680cf01922b3c0148ae4831b034c0ea802f057609dc1568aad018e01e436a402f81a6031c01781d504ee2dfc15882af155e2e4c0d981b116522d0410980c9031a019c573421381a600bc10986d4856b0af4555421384ea0fb433185ef178a084c17a81390afe023c1fc40d384ea00bc5b3827704ea2d8c063802f03aa0acc15a82ab0842106413b827512de2a9c5b781b303622d443378b39091200b613a85570ace000c5ba8b770402086c01640c7805e07541558421083209dc00a801104ea034c04080c9025604a44b780c716ce2d8c5848ae105660c645b7848f00062ddc1cb8ca0818f0aac210841904ee09d416582ad05722bd45728b850d1a123c2b38b8717120dd418d80c685970aac210841904ee09d45bf8ae715ee0abc5c9868d091e159c5cb8b9906ea0c8c06340d3805e07540698aaf04ee0a741568aac853b09d455340d3805e075413b82750e4e034c33183ed050b0aec15a8b6281a709d42f78bc501a604e42bf808f09420c3c39040d384ea0b2c17a8b66805f00bc17840b197b6321a017c02f1aa20752017c1d505560ce401782850cc62f142bf84a10162034c06a81d504f209d418983b507421e9c1558421083209dc13a827b16c6363c5b7829b0912000c1c887b4850b0ca41f6402f81a602c4194802f061210642bc8427038a12d413a85ef178a0bd409b857d01c2136c1c587a2805f02c40ea82ab0672034c194802f0cc60fac1e383010f4d00be17582750bde2f1409b81390afa15fc070802f09b610ec2508377050a18ec0a7815b0bb61c243bd8c8d1af508fe0b38169047d02c63d5832903aa0bc41f686630bde04dc5e2857d06b603943308d5d055604bc2ba83c7073e0b6c16f834106520fb43318bc50afe17bc09c8137004e053c0ad81d304d6025c2eb829d048e1bfc35a80b10e9d0a7613586fd0d661cdc058c5b5016235da141c4190842109c65b41d5853a0bc43ca81d504ee09d419b828283ab075417c879507821af20eac1d50f710be6214857903aa106428682f905fe138436f42ff976a0fec5cc41d583aa0bfa180c27504f62fdc0ee83fe85ff0a7417842ed84ee09ec225429d85f20bfc18082ed053a09d433185ef178a084c09b81390afa15fc070808f09b612841c5c3770f710c0614e83010cc60bd62f78bc502720bd42bf430185f20bfe1f583c307960f141e3827704f60e2a176c2f907da0a7413a866304260fca14ec2ff05f20c0413a82ed071a0a7433183af05e10e361c687b8875f0ebc1f543ff876a13c21e0c27704ea121c03f82d4871b0bb41c682ff05f20c043ca812f0aea0f0419a86d5075e0fac33086630bde2f1409b857d06b603941cf855704ea2de4366827704ea2d8c213842100320c7418f8b7315c2131c264865d0b1a079c5848b771672117429443c186ae0bb417c8301026a15e41e08bce85db0be4097857504f209d41d083c307fe0fac33086630bde2f1409b81390afa15fc04784a1062610041ad839f05da1e7c213842104ee09d45bc8b63063a2dcc2c784c6880309d41e182f907fe0fac331829d0f710ffe17c830105e10ebe13b827b078a0f1c1e487a908961ec21c6c2f904ea2d9a17fc2f906020bc417f81390bde0c2633183ec85ff023c18482f906020bc43ca8579083209e42148275071a0ebc1ff879f1856143417f87a687ff0be418082f10612023c1c683af04ea0f1c1f58663178a15fc58383f989420c3c1f9c29d0f410ebe13a87a50f5a0c3c1e384a107d62fa42bf438d8fb20be418082f107da02543318bc517aa0d9e39f82470eb50c2617c83010f2a) (ReplayFast.packedGroup 6 0x109c20c8195096d073e041851b0a3a1f2a0d9cabf057d06c60e98138832f0f241e58716832b0eec25a418f8842106413b827505a60b44245807d0db505de0bb818d829e1b6a0bbc1d50f820f14008879504ee09d4387817702f70f9c19482f282ef058c3c281d50f8219845e08cb917761db40818d1c82c7056c36d40d382aa1b6a068c2b71549032e2dc8268817f0f6c13b827b017d031e19683ea817f047c652406b9a6e19541b1403187c200c2034cbcb1911019e12d8d551ab101760fa822f0a3a088a029c27904ea12cc0528be4809f0edc1b84031877e2f3a017cbd1026d009612d8c1c804300843c2802902ae1bda010c0250eb600840188021078200a437340218032004413a827b0f2600a401086ed077200bc3c78663178a0282018c031004209d413d83c107721c94391804d878a17040504031803200443c983c10e4d00be6248790804b00a401281550ded009601482490d6d0086014827718a6008437581550d8d00860ea8029004a008437d81550dc5009601480190de2055436a402180220084012822d0ea60f0438e40258792095413b827904ea09ec6998c7f0c6218d425086a50c5e30ec1f5851706520e441d0830b059100861e481d504ce00a42bc8019004215f426d80251a6618c43528c3b0a2e00b62d7856c804b00a4010857f094215f426d83c904aa004413c8275004a0f043768c73029a05ec3818739194e12a4330878907d60ca41de40258dce055435e402184ee314c0ea80110d361a8c2e48021004a00b43ce83c10e6900b612a86a504f60f246538c3b0a2e144437281550d7100963528bc104ee314c0ea86eb0eea0f2461d814d0a2e1c041cb810317750086699826904b61dd200dc505196900660ae818f00221e5413b827505a601fc35e401581aa0d02008c01904ea004403582ab084210642448275004a031c00c801100d606c400d8b39002a06cc0c6802d16f1006e13a80190022031c012806b002a06cc0c681b10556108413b82ad00622d04029801b172a25bc0bb886f173600bc5cc401b8032004401280c704ea01ac0d882ad168200540d9818d088a180c265863902522c3200acb51055a2d5a008c04d018e009400d81b3166a00640108053009a0094063801b03620054155827516f22ebc222805d0c062bac26580cb058a00445d94021809a009406380210035013600d841908420aac244856510de031c01281b10366005400c8275009e11840298067017e183c602804d16362d445ba8439129d01360638025003606c420c8421055612242b28019002a06cc437804f08c2013402980bf0c1e301413a806704d610dc2228add162e2cc459980cb099e086c0088069165d02fe2138421058a06540ed80bf108213245ae40bf884e10842648bb080cf2dc45968bad16b62eac018802f805e2102026c019018e0054012801b036606c421082ab10de013c2308275009a183c60280670a2a2dc2033c019018e0054012801b036606c421082ab10de013c230804d0c1e301413a8067087207440b1805d05022d42033c019018e0054012801b036606c421082ab10de10642448565009e118402686130c5a155c58b8b311666086c094833280bb0744033404f966e2c4c5a18b4503a208041b3401b84ea005400c80250556006c15780bf01a2013c02e81d90e7d02fe13a834101a62de200dc01b00322ba405f8ba706461eaa05fc0250556109c21084c701aa0cf41a083b1039d006e15580250196065a00ac02501aa09e400a830504f60eb41558c14802b009406a82ab00290066063802504ee09d45b18019167a06c45c282b916fe03541558277004a031c00c8b3d03622e1413a820316c5006613b827516c6006c5bf82b90031006e13b821700332e145a98213163e0aac1418b8c802b063c1a140118856109c210841900360054008842900320d0419e80c1017e131c1d881f08507106421084890aae09dc13a8b63006221bc2b28b891716086c382421784ee084c58f80250556065c06580d115ca2b3c31f84cd1291084e13b827516c6031c01281b3170a0ae45bf80d50556009413b827516c6031c0d98b8504070ae45bf8197831e0d02063c2ab0832108413b80c7032e12345c2419784ee031c13a8b630022005401282ab01020ae406a8b7e818f0aac2108419091a031a0c6c27704ea19bc59440c78022005401282ab010209d406a806a80bb09dc13a80c7055e01740e98b70818f2cac0e88ba480d701ac5b382af172501ae15982ad16dd00961558421083209dc13a806b1b1a123413a827700d636341558421083212242ab829d050a21bc2b280250b0a06340d780c7032e08045c482b116e9065e035827704ea368c58f40c784ea09dc0358d8d083210841558489050a00942cd80c70fb903d66b286a0818f0a0c13a827700d6363420c8421055612242ab829d050a21bc2b280250b0a063406383290b46166c0d7819700521d6c07a86f6832f09d41ba812d041e040c1f686610cc62f042f78bc50406065c3af874f00522eec374814d0dfd080e3de877b00522eec377814d0e11065e0508d370f0e1be45dd814d0e250636035827704ea065c5c58b89167a133c622821b08be06320cbc2b116ee2dd459c845d099e311410d818d9ad2184a012c27504ee01ac6c6841908420aac244828510de031c0c68025042e)) (q (ReplayFast.packedGroup 6 0x11602580850441007e00f8044802f005c69c40038ada000c2b941d184b60f246af4025829e090c563895703a20bcc012824f158e25e2012c24d048e2b1c01288a70422040c114853512ed084612c821105f2085c4a082f112cd0be612c893d12c60bc61e9833d0559084612c83cb17760ab42fd8d2f127d009612681ed097a2b1c10888a919da040c1148517004a0bc2108c1ed048e12f456382f904b208446768c5519d61abc35885ed0c6217fc38c871b027204dc17e8c91010a0364013823500960d9217ccac712f50bce56388cc83a32b1c17988cd049a07b412384bd049e2b1c12c82f9063201a44a287190e36228c1ea858919da33ac35785ed0d3604dc2ff8b0701b2324402581d08633250c4be8d271ab10be612c81e9034607b412381a5049e2b1c17c894312d208cc1e98c89055a18c431a8103178218bc11481430a8e16345fa8b5506320fb40ae897285f301a449f42f589c608cc18e42f384862b1c4ab42f182ba2292177c3db0a66166c2ca42df8466032a15cc0eb005d00861ed82de8033006401042b585720ad216fc11f1ac50b362428cd284f70edc16f412187ba048212fc2831161085e2d0821683c712bc3c541e187b6166462e827a836f0f6c13d859482db33f418a801a8197032c1f4416b83c62bb40f08b4a815702ac3c082430e7902ae39e80ab049a1bca055c6d701560be4127872e815705ac12682470eae0bcc1778423083605b40b587290f9e1dac05581b6844f32bc648413b83ea097a055c16d05da05b40558535044d02ae09d86f30eae0bbc17883430e2a02ac1348d2f0bf61cc417c82f481571c5449182f102d618c43198635178217bc5e2862f059a050c09b820507d6040c05780e1065202aa1a1c7570de604ec17886b102da365428b8226827705b409d430b89b60c2a19ecd6702810cde116833397a615f2034c23300d22f52191cbe918910c7668d826886270f2c1348d050c6218d40478bc10c5e050c1f580af0652035a185c0e11b410c261e48588860b13b417e43018b960c040b683050dae03240f443058e8a1cf40f9878083bf1a9431581df0b11078e0f281e315bd0c06182830100f21b5a182c16d02d606d4180c15b0d750bfe149837085f301e42e542f584b205b435f822d0d860bb436883cf0282040c11242f3845a310469a40ab815604b2178c25904b61c52177c15d0dad0bb608f837885bf13fc5e342d187b635aa166c71517761f52165c3cb07aa0f4c53442c9845a35c2163c1790b250b1603a817d03690b0e284868e8577119c63342b790e20cbc43f405180a220aa159c809065a201a158c10b045e147412e8bc8855b2f0c0a0429d8036301c67e4059835a0162142c5750c310a0e0aa88568503110c5f8412186a604841ca427b8a8614f4061402f805e0bf213cc5ef178a350213bcbc1177500f61d983d707fa352427f8da116222f5c01e82c284eb17bc5e28137179a15f2035c0eb00d501c603b8071003909ae107831506ed085e29a8ca88427018415141f789aa0da428940db81b608540fb85e70219074635486af0bde17fc0a181cf826e19ac09c40118022354a0cbc0111a3d06560088c6a831f0044662418d802234ea0bdc01119a905e6008853e820300440804177802205e20b1c01117f5026e008809a8267004461240c3802210b200ec0110039016e02d82c6817f10cc6058c3081470f240e740838b9200fe1168d32806300fc18a82470cbd00a6008809d014500860998a3a80330cc41968a408023063438780190fa6084c01080291aee001c05780110e8e1db4563872a802300643e98011059a19845e08c270f5500a600c87d30796010a010c0190fa600840bb87d8802300841ed80bf00321f4c0bb818d042609dc13d80110726040c01487110e061c040c7825504620ca406583ec805300643e9821304b2360a010c083005200843f18517006200440614031806209dc08f839681a72c845df8c26806300a40c6803100221c0a018c03101071f8c00c87d3004a084a018c7c100421f8c28c808300321f4c014879700620cbc1f6805399d61982018c0210fc61eb428c87a8805300643e982130fc606340cb803106520fac3308bc10d4a085c10987e304b6063400c87d3032e00c419483eb0cc22f043528d950052050c5dd8d9302c600842d88277171a0c8c650402980421f8c0c68028806300840c740298e22146438540218052008433080190fa606340cb827704ea05ea014c0110052034c3764029804219842f6801100321f4c0c68197005204e41f5879b011e0ca436481d100a60652010c01104261f8c00c87d3031a09dc5e086a51b2a145c1358bbb02060e5c0108ceb1b31008600c87d30426008409a8bc104d62eec081818d032e058c1f486630bde04dc070812d00f60582010c277042600643e987e30d4a365428b8bc104d62eec0818397004209e401886f684f300640b182770b5e1f1c1c18b8c806309dc10980190fa61f8c3528d950a2e2f041358bbb02060e5c0c6803084d70634387422383ee18aa10dcc930b720bf210bc2771876145c1cb810317761c3a109c1630f09080e0708136840329845f541f189c6367a0cac27904ea0c340ca830e83ab0ac45c1402b886e00aa0e7c5c10afd020e0e780830fca14943e241d183a21e7c198878c83a30cb41978788832b) (q (ReplayFast.packedGroup 6 0x2cc6bb440b87962ff2204c397198e193434f42e9893a0ba2203c3c70581100e20189d7146e139c51344039452276427089d28803314c1ffcbff05d90ff612d866119be19b21fcc4db00590fde1e3888487e7211c0508888856b1a5400e40d195620ad40688b60878711f424080c2877b0d2c0cb83f707730a3434243b18a760d8e08f8c68843f047410f435384aa0d4a183c34b076a0c1a10fc1130039081e1e380c682e735246a684ad02ed05c60808592820b1a9462a845917821484694821f020a081c0b8817306c50ebe27680068107020c33643859a5e3222023c56d008e15ca1b3c4a119d10bde147837484ff09fc17b405f822e017c29a8c6884230f2c108436386c60d9a1bdc3eb17d205d2108c3c71225070e0e18368800300041084045800201120e7c001039d002e000800a86df00042da43698002186a1b3c00108210d8e00085be86c30dbc2be435f958e02bc35542c18b822c1a154c32d097e364a137c6630bde2f1413742a7815e2dea139c2650aee04c45e086a5043e18aa138c5ed0d3609be0d8857e84db09946828d2d0271043600084e300962f5466c86a101b2039c2e3810d0272206c2f340ed8bf61aa45818af11a55002623882a880030ff438683b100020ef2002c07901ad00062ba87db01da00041a583b70012001402dc23b19020f6c02d423b87b60d2c1db85830a0e016e0558c7b0b2d002613887e10012096407680010476016c5e086311aae001c010826c80b70ec41dc823b01da0f6c12c800106960edc5dd8103187a2f5c2a3826f0466355c31985ef026e03841b8805b06261b62137c34b076e0ee413680070c6617bc09b80e106e614243ac426d876e0b0c3a5423b8b361f5a004c2450f05001613887e0800300041d8823d077900061dc83b107960fa433185ef026e038433685c91b06040c1b180ed027a04d41b4836702c20e142cd87d700021de40038d150ec900061d883cb000208ec3c140018f060ec41e583e90cc61944139826d06be15741b0866d0b92199c32080ed06f60024002800104de001c08685e90ba2323c16082a704961d42153c6630bde19845e082a6870b09c4399837980f204b21b3c2710b3e10021b1c3b115360ef2153c13d07620ee409a836904ce2eec09b81610343040c1b340ed86f20ec413883bd078603b41ab83b907620ef41e583e90cc617bc09b80e1047a360c08186610cae0de42bc8271081e00041398409080609bc1b183850a2e149c34586910d0e175427483af0ede08ac3968c8f0dba067c0d0807915160d9415343af89fe2a62076c3b907620ef41e583e90cc617bc09b86510cc2195c1bc857904e2103c139840904de0fcc1b183850a4e1a2c2f1868701da34dc3df83af0f7503b6207826d00120004139840301da13ac1af43f384e20f0e3e487c3075f166c54d437986f20ffc1d7824b07f10ebe1d883bd07960fa411e8d830206198432b827304de0d8c1c28517075e08a43b243af87620ebc1f9824b0e990de61d883cb07fe0de43be83c304750de61ff835707620f2c1dc827304de0d8c62483bd0cc2198c336823d0cae17bc2e48385026e101c3b082691aae15643a5871f06f2142436280791525101e1ff83b107720ef411e8c490cda172433185ef026e09bc13986610cae0e146c1813919160d5c12584071aae1e0a203c08f0a2e040c057823d00120004137874d01da09a42f1855b0b9e08ac38d8c8f0d8201e40cf8a911516304406b43ff876209c41de83ff0803056c37043ff8b3e2a6a138c3b104e609c41dc8577025e0f2432243fd829e1b621fdc3b70266160a154cbf50552018434f43f98f661d541b0c3b91a6e03ac2f8865306c10fde29b852d01850fd6070827a87e70ee4139806a82f30edc2c184b1095a05e41638c37031d0fc608583cf055908be0fa822f17c10fbe08c82d087cf0cd469f43e5850e0cd4651830c87af138c199431b87d60c6c2c4436184da09cc1b043c38466092c3aa43c18a8e34021dfc5b30c450ef6139827102620f2c32243b98dea055436c43b186d21f421d7c3c504da09cc1f483af0476198c2ac8d8486470c8c5ea423b84e609c4065823b047a19121d7c27304de0e145f68c48871b315418dc31b19210c2e5e285ef026e0c2c2be438b87ae30f21bec163003a0a3c1b843798012001400080ed0bc632521bbc47105490cf61458c768327048c2a3819280d713940354191850e0cf426d8545194612840c88c2a86df136c2bf84a10a890da60ae86d886cf03841b2c07b02590d8e139826f02160e1c32c860119710d761ee8bd680b711c402d43599a2e1a9a1a9c3c70195052e0bd814a868721e41968882844f2f043528226867b0ed466c857d01c21a84684845686330ed427f8ca306de34641a684ad01850c062328565091106de224849b018502ae05581b683c302ac0f042c781560b1a038c0ab00e100a60558028802302ac00842bf815630020cbc0ab032d06560558194831f02ac0c7418d815606320bdc0ab02f505e60558178820302ac0804177815605da0b1c0ab02c5026e055809a826702ac09940c38156030a00ec01d01571ca40558300857b0f1c19781f08157071405541b3857e06cc5cf82bd15650bc63528bc107aa0bc40a042f9960a2fba179cbc10d4a34ac178cc391605088601a844f0ce1084606c804b0b69) (ReplayFast.packedGroup 6 0x32ac4f5810304660ab20bcc3fb02f212b425884f9031e0b1a231c22d089b092c4f5441d829e2492136c26d1385102619a828717010fee65d817907f6141c26282c68777166c6a584ff1a92308425681010186164c231856887730f546a741739a9605ca1cac46f0729080e101834b07760dcc20484f906d50e8628383b882e3166c6a58171064e063c62e80c2864f166c2798c2082e310742628170812b099c04a426d83e6267a055cd2704d10256517897102aa053c0558079064e025411d8925118a280c1ea824713d608b4017827f0559025612d814f02aa267c49288c5012a0f5409c85ed1782050c0578ac704da280a193c14f015624944e180d314cd05fe241817e859b166c1d0423b833219cc11d8ac6858b14d4678423b817202dc162801c844303bc07c801c815728bc055814f02aa231411d8a83124a299c1e98327138611345018a81096e0b341168d5d055a0884538810305a229e225bca7f00d20b32226c14f124a2a0412c824713d60bd453f83858a6a33c44b8432794ce2a046138bc10c6217ec1c282cd848e27aa13fc1031a1508ee4cf80b1150102ae517844d1506093c0a78327133e24945338c870bda2f0461389c3015629fc63883a11ad902ae64385ed1782309c4e183d304b2050c05785f30c86025425b8a03197229e46ba8971098602ac11d8a71045e09fc4f582cd149508ee1a5823a896f2b1c4b844b5831e165a193c14f0b36267c4928a6714fe0254643832704b20f4c68285ed04622f044b8835f140511360aa88c48743313c29a84bb074e0e8426284c3089a030c27e856b0b050cae1198d7882d30d1c035416782ce05a43154327938607cc51742f989c60be2150c37f064d09fe16d832b04fd084e10982a0895f35846ac446d845a08821d7c51b075d084e109846d17fe07ba0e7c2d908ce0b4a06cc0d9039d12a62d08c708937040c1c5449184aa032a223c4471169123e25e8c5a891b07cc46b4489865a22fa161c32d058512164128c870fe512061e283c714c911f61388ce104e6072c2bf410d97aa1a6c5e08d2b021a324211dc3b7190208ea23bc0e701c60112232c19900fa351a21dc43b11711186198832d1485117e25f832f0b9911761e3864b018d116e1e383c91235115e3fe8c8710550fc64018095105d0cf61db833c87cb309c537422184ba0fc2011c3b507c9007e011801e835b06b4110403d8b4e00f2229c0f5111d11362978c9a8503158c14041f7889a07da156c2590559114612b825b04b22382227c25704b2237a225c44b142a0cbc505444b86620cb45064447990e2632222ca19065a287a21dcc87132910de1e38914884f0f1c1e5890285870984161442390e612a4414441f90c20cb4431441b89b2140c06140f5848603d2115c3db19fe151c1154409876a0a341b8439187220e5a1ffcba315aa114c5cf43f3871e04b21cec1a5073908ae0f3822a809f0d2c027439d8a9208aa1c8c3510a9905fe0bf81bc81332ffc04c843b037506d60da844718650dbe2bf892a85ff044c09641d58a020bfa0d9c1b315662db4244846703a90b0e059840a85330f7408c814a846f0edc1614209856e36920eec077025903d612380f483270d2c1c88065187905be641807f15f904861ce83e881eb219c12683e302c2093c0b7884510fe04841a580f50412077433086630c9217bc09b8c2f01c202bc691823705320c940c98878864b0f1c16d832d064907761e380c7112a064e0ee88770466138c19b831d10a2096c0c9887a841305bc422887f01ea04841a58c7d0412198c33685c9007e112a104c895078e031c0ee887482df09343fe4121849a03d443f83c7108a0dbc090816f0cc606e62f78d37110d05be1e383e882431ffc3fd842704660fa406586630cca08e412d825904aa095c30e85c310061fa43f887ed0412157c1ef8c2f19fe151c05d81e702de11dc090807103721faa1b7c36f05de093443f88450ffa221c69b85ed0bde1a94319803f112e215c59082ed1062066440e436f849a108a1b5c18f03c108166ae8a6c83bb11bc0ee8d2281eb09341f180f510be20e43f98863065e0f1c1f586630bde34dc432813701c22f14127886b040a15f413c84db076a0dd419d8c071651048e1b785d681eb0adc12683e306d609341ff8123108a03d420f880f07d608cc6cd86630cda032c40985ef0b92095469b841b0042202a07ac845049a0ffc12780f5078e0fac33183f306960ddc61740f59102220c07a8bd482471fbc3f487ff0ff208cc1e380cb1b36095440187f1024610221ffc24d108a093c21b83e3088a0f1c1f586630cda17240b0803f0bde34dc1ff834b18fa112e42d83ef1a5e0bf442e43ff87fe2152222c8091106357443e834b18fa214c01f86350c5e0fbc1f583c9110910de3f787e90ff20f1c1f5866d0b9200fc3f883ff8a76345c1ff8436872b0e541c8811d0ce90ef629b83bc887b0eac6c444098a8e10221bbc11907ba14441bb83928877122422381b48873337401b896e886f051c1cb443390b6001c44c442d87d610ae331866d0b920e12214c5fb178218c41c243f38bde2f141f98801111634dc42444278fde13943ff4423908a221c3fe8d5d1129027e15a809f0039108643f832d10e9107e1e583c71011106e4268837100a216420cc2591aad0fce1f9869d0af910461188332881f))))) (q (q (q (ReplayFast.packedGroup 6 0x92c0fc801319e6054400f8015022e08946818bf30aae312c0958c1f0ac206b42b1803501020aac5af8b8d166a2ea457d8455017d00d601b83fa802b33cc0958117044a069460f83e30b5a0054107803512b20a6462840158256045c11281a5183e0f8c0d684d318b20d6414c81dd054a079c019803702ca0a0400a82b708720ffa00fc013022e312c00f8d03111e04b407780f90442052c0bd83a9011a023c0c08c48803f004c08b8225034a33cc60f824b02a20f8c2d6806f025a2fcc2a58c5901fa03e420b818916be2af45878bb5166a007c1558295007501be08c84af0531004e009824b00de0544125830c80df10541f18421067e01445d040138026092c0a8806f037a09f2106c20f059e16bc2b941bd87c60c34668820880df05440fc801304fa0da444785050aae092c1f181bd025201bc03f8075054618dc10685af161e2e341fd838306a106f6009827d07c608340de8567090e08221b4c119053203e41b443518b6e2eda186c3e30b5d09f61f1827d09020fa4278888e84fb0464617829901f20774096837717ce00dc1d183ab02df005418640138026092c0a8816f19ee0a64240843319ce03f429c8cfb072a0d441c8827d07370adc1f54391803a01bc2764351835e07a214cc677053109f634a808f030313cc331416f8496004c0b784810a9e054444784db07c616b41f486610cc61a945e28391176e14642be889c82df0f7408c8c2f0cee05bc14c8493082603e403a818103ba0a941cd83510a1a34940de40138026092c0a8827d074e10ce240854f111e0f8c2d6849507d22ed45db86610d4a0e44270851911390e9e07e8cd68723226c562885884fb004c08c8c2f0cee0a6407fc0f9025a07746bf820e8027110c194827d19ce03f407f84ef050e348469f83a700262e040948077029509f6221832909b6092c0a884130722223c240849507d2122c331843304fa17bc250830f1b2213921c8c3dd023230bc33b829901f20e4207fcce701fe0a621c8c1dd054a0e4221dc43b143913c633086a509e11256444885518ea2232245cc49068e31ba242c48510c1110e1f686610d4a207c4118aff10290da603a812c85c304c41f486611782198c1328c23183a3244695823f092a116428f838106d21914190808705c111060e782d90916110c2208544813b02dc172809d0119140e19a8c2a84230f1410844fd948e0cbc5314481879212021cac39502f511fe281847e89db066c0dd447f89da063c056419d833a11fc0dd44ed8a0613dc2b084ec8867198c3368bc50b9215ec219886a89e717bc09c87fc89e32054562882289df0f8c34c881689db063c663439187220e4a032c06507e903fe1a580fe89d7121c0de44e5900213943fd44d5891a056c26a44e99196034c45f44d5842a132426a44e585821ffa264c2610992322a26ac48d01e6056c40644cf922a12fc49644cd865e243207ac0f50fe621ac058882488c70f2c64584631b05132e0598a20898f055444744ad92ca0cb44b040db81b618aa244c489117912360798215091a12b426344c9816621fa263c48d03e6091c46b448d891a241225dcc27143d12de34d86a11782171c0a0827f026d12b66bb81f30166091c4cc448d84c2322c0598a1e88d7243c1038914883b243411ac32f1229088e2468904842b26940cfc46b048e12b421f841d01e608540cf410784b20f2c09885751892032c6c186610cc6042c0838bc5046a15f42bf862709ba072c111419f9356325c0cf89c11892198c2f78bc50afe09244bf81b11159067e1e5867702aa22b40218c8912fe09640588271139226dc5e08d2912722eec4d380790206067c257c0f9025912b607988de842b237c64b89ab04b208544e084ad193a347210ac9ab02aa317c12c83cb026215d44bf88ad134e09c40218c8917822eec10a862b0396072467140e584b20f2c3308663178217bc072412382463232226c44d026d03965dd8143026e04e407480e5008912b66c1810b134d10fe21f846b82b620c221fc9c501e6107446f83cb087e1d0c4d588ad04b211ec1608bc11776050c231c0d9089b17bc34940d98096036409b443f82aa20c220ec24b138d0fee5bc8ba9166a10fc5c643f785362dfa1fac0090932331a1d0c663189109be13783e886cf04e42bf808f06cd03ce0a7815101e6219a1cac14708d509ae5e285ef027204dc2bf808f01c2128413542c7978a0d82079c14f058d037623580f301ba31821bec33503210dae0f988aa86bb0f241fb42f18a3230720b7c34b02320d740b78510858f21141238267192d0ad61ed85eb0a6606341ca426d87aa098464385ed17821a946958c91020608a428b81e50b1505161308144839b15d41388c7f039a3412101c3b506f907860888228812b093c04a419f97820bc4648819f015e00a415a41c181e2303a0dfc50f0379025604a815b145d04261a583a107b607841b5853d09f20e52082c3350a8901f603e833501ad025620e820314060254541899f02aa231422684af14fe08b409d8a7907aa1f3469982ad0c6218cc08486a504e617bc30e8b03038206fc69b810507ea29c2101c14f124a09b404a8a831a8a25c204ac26d012a296c1638a03083a118c0aa88c5191205c453f86310c662f042f78cb914f2092c10189eb045e29c2163c41d012a296c1368a6702e229fc1e989710496) (ReplayFast.packedGroup 6 0x1d40a780bf022e028c02b8d370bda1a946ca8517018f31a440e40a38026028c2f7866306ba0fa205fc0bf00ae34dc2f7810a817f004c05185ef0c6602fc061c03f10b902fe009884a814734dc4254075829e1ff2037cac5177a00fa02bc013108900ee1b588ac805715d405184a705c1004e0fc84d5002600ac01d806f00e900ee01d805702da33f40c180fd0a0a365c00983e3049602fc06c815b019e0774604812501ba0a742438cd1182616bc20a81010a56063c24f40bf817e069202bc02b002601d40aa8057113d01be0aa889e80af00ec03a80c300de0774063824b0056004c49580b1121e015c3318106818700ac0098929018e092c061802b002623f400386330bde2f140d8836e818f092c061803b00ea055401580fd0026236c46980c703ba01bc46a8c490cc617bc02b813915de2342063c3c711b2233c07c8d3306660d2c31a84db18c218bc06388d081f3235446c88cf078a124206cc0c304ce004c60c40c381f200ae01d801307c60f2c03a802b0a0a05b4067812903ba040c0ce8c0901862eec5e08661017e049406e829d07d6121c1948cce817f14140ad80fd046e0c1c05f829d0b5e3342061c03b00ea00ac0b68c09019e0774282815b0026030c09280dd079606f422283ea818705b406781030796030c0d483ea81870c1c222406f80de030a067c0791905032634d86a11782171c0e5402b80ea05540d688a7007607e403a8155035a06bc0ba824b01920d5c06c81e90056033a0f4cc4914f9036633185ef019e25e2064c8ab04b20f2c0fc80fd06ae036466b84db03d215f401580c90d3507a6624899c81b319843318bc10bde2eec49982590796036423d417587960fa401d807502b605540d6824b1326198c5e28a330afa136c0ba88b704d628620d7c1ad03f200ec03a815506ae08dc06181af126225e401588a7019f09641e582710193036413b402b81fa17dc351802b0af9030e33b80fd1896047c62b839d19ae04b42a0850b019e01cc06480c3003a07b424e808c835f07e401d807502aa056c11b834b079603f41ab8993146606bc34d86a11782171c4fa88b704ba072e0a080d9978215d4098814302ce03620d7c57d02ea136c6308a18835b00ec03a815b079603f403c81ad03ba072c0968103035d07760cc8673189635cc00e80b7158d072e1e583e9037b19845e089f5197228aa0d6c07500f200ec1e580fd00de04b408181ad035f2da45dd41ad80ea056c01d823703520f8c2d9834b079603f41f58a33035a318422241ad89b6142c27d857d0d362f040a08d2b04ba27e41ed84b483530f2c3308bc11776050412e89f4834b03f4183829d090e01fc609812d071e0cfc16b4075849201d20c4c42107d900ee124803a81d3001c449405387960fa402983cb01d1020612c83cb1aee032c0578080830301e4683416588420faa095cc870bde24b4085c6631925041e624892081ff198c2f78c87121d03e60098241120903a612f83fd07d10206543897b04622b1c504403b8496020401d808101d222aa077c483195903a6077808103b607e407c80e584b215d41e5813107d235dc6c186630bde2f1411f8137027203642be857f01ca03a4042843506b60004142867905ba0b6c25540f9810220ac0ad899281df2684040c0130102227c009808101de10dc13740ef8102004c49540db8fce15dc11f408181022324040889514ea056c06d8a3307960fa433685c91aee02bc5428979000e2b1c50340db87960fa433185ef0272198406d81c9151233ac1398a0681b70f2c1f486630bde04dc0708661178202fc06d8bbb020629f468e8cb9140d036e0ad83cb07d2198432b8bc1026228845168347197227dc68e8103070e360c6c3823d063e191205fc4d90a6617ac26284c3031e106c692856e81030f2c1f48663178a19845e0813103f215d42be857f017e1ff404088c102b6155c26e88b704b235dc0658bbb020e072c02580da817f0f2c1374081918e0b04460402d80f600b425b8c4680eb004c1f1824102c101be0cc8d8a80c70f2c1f48663026215d4160823f08c50166194842103220ada02bcbc5188e09aa01dc01311ad00ae26d8cd6802b042c1564013829e004c00a805f0056015c05d80bd0442083c01d82cf0ade15cc298858d00b207aa01dc015002600ec02bc02b00be1a7c08a8127041e06a467c803583da07a426181af020215ba015c4f708fd00560a68013006a05441f18ce50496005200fcb9516ce2e4c5cb8b7f15a60abc015401587c6054400983bf006a015c05d8221002a04641e0829903ba01d4019803715fa0ddc07f816509b62fc42248ce9067616cc21c8080802b004c01a8057017608841f18151077e007c6798075032a05ec1aa8014803f0544009803500ae02ec11083e3077e007c6668959041e134c00a401f82a2004c1f1801e806b053412583e302a2004c1df803500de333401d869f024e018c05f85b3015a063c27d84d719ee31846cb81950152023205fc03b0d3e049c08a83e3077e00d40378ccd17e233dc10781950b6602b424c80bf073207a205fc3e304120b5416b847906061a52031c01300761a7c01a80628103251c4af895d0822254a01dc0bb017a08846be4035822e312c34f8d7d0176088200fc117044a079c2d980ac802b33d42a84013829a004c125815107c6007c0958015041a)) (q (ReplayFast.packedGroup 6 0x24341be892b014624a4119821b125a042410880cb04aa01c205dc009046a0fb433685c90cc60aac2f78009002623bc46b889f007e04bc09b813911fa23340198079033224b464281ef058a06d2054c26101660cbc2054017802e289400b8013001224141e583e90cc617bc0548d3713a902a600b88b680ab10a4613401f84b20f2c09880130196360c1f481030cc2198c2f78137027203840fd81ff039204b43158079030a2a5200ac22d0029005e00f8055002e02a405d8997133634dc2f78663040e266205dc01f00aa005c0548259017a29640f98cb112d626f4119822d017629cc50082c514ed02f600b80a9079634dc2f786330cc607cc01f83eb017a12b44dd8ac713fd02f610384ad136e2b1c4fe40a9802602b44f1820713cd005e06783cb002e12241f54055803e015405440bb817a1edc12c83cb03b602ec3188633178217bc5dd8143026e11dc09c40bd84b20f2c0f989bd017618c431a8bc10d4a18bc18d40bb807e25ac6a28a00815b004c3308663178217bc5dd8137020603841bc893e80ab09641e580130196360c1f481030cc2198c2f7813701c204b403c893f00aa08b469b894b19d625b2054c089003d022e27488ac802f19b42e4803f002d022602080ce80eb081c487401f801201bc004801f009e247469b85ef0c6600fc038c8cd158e23f2037c22311bd0196032898f1a6e2602032cc87026e285c07589d080af02fc4c2405584b20f2c1758041019635dc1f48d83046608b4331804b0bde34bc09b81391a6e039c071808500aa1cec091405583e6280453a8a73059a26f2028c6630bde34dc48e404f8012227a020c2590796032c1168016803f004c47740178076229c563825e8023046c0f0801c801b061c020400982a203440a6814f07c60024006833f084210540288b94801b00240a780a9001a01d41f1833f003e005c14580f5002100de2238a1480230f7c0088c2f19ca1a7c032819505ae34440468d9705ce04ca00bc075009e005c1a58376802f003403a8009076e007c0a78017009e015c66380bd0176058c037803700aa05ec1498673199901be6be804e80af0f7c17483ad069e0d340bd8291031d013e004814f084200340098c2f0d3e223c08b8065031219b42e4808a803f053c00483e3001a0cfc03a83b7003e015c05d80bd02c6013c1b880711701015e61780c10d3d007e03a814f001a00241f1833f084202a402b80bb017a058c027837507ea141c27c818f001a331c0568301002601d41ba8149003d015e03a814f001a00241f1833f0842005c6178ce50d3e045c093806506ea141c27c818f00ae331a00bc59b015a188c1938017031d015e666808910e100260a88075029e00340a6801307c600241f7806f185d0026009800904a500460788127029500260a78c97001a015c00483df00ea004434f80bb017a058c063850709f2063c62e81331a2203741438d2105aa01c61a7807081bb00341ef807500221a7c05e80bb02c6031c28384f9031e004c02b80ad0292053c1f1834101ba0a3c07accdb02f5037621e8bf68023015c00683df00ea0ed40088117199a109408a810f00ee0eac15f8473069a063c0a381ee81a3053c64b40c7876a0dcc1ba834f051e052a060c11502522e02045c0c107c60d045bf829b01150306431883f007e214a045c85f107600fc427408983660c040684057829e022464b800d198e1a7c03a80bd0176058c02b4089801a331c03a814f024e015c64b4077876a0eb4172820280af1314261813306ea30dc146818e801b054403b8075001a053c447814d0112004c1ee8119187a145c02b808b0686107c12d8d950d521a945e2857f08460cb4413883d0fee04bc6978d5b0399022e03b8075001a053c447814d01120f7408c8c3d0a2e015c21780f510c1022603a800d029e223c08c8c2d07ba046461e834b07260edc1c4837700c2022c0b1833d0382007203bc151018d01be03b806f06960f7408c839306ee0184060846f05ca02245fc8310818f01d40a7800d111e325c03bc34b07ba04641c98c2f06ee018405d80dc80df0d2c1ee8119072630f42388bdf05c604cc23783771859015e0a78896806715dc12d861705f900360a68151001a053c21083c50ffa0fac02b866310ae17bc08b8485027200cc2178517018e325a019c3f110f5003e5638930801b053c0a88c9707c601d40a7806f10ae045c0e0800d02f62b1c40e400d876a003c00680fb051e080c09683ab006601dc0b7406f829e054402bc057112e01bc43340dd82c6348206cc0fb05ed033e00988ae817f321c4f140a389fe01ec0828287066a073c258831880eb053406780a3029e004c06c815100ea03e405f806b01ba21a207cc075029e0364051801301f203cc06e8d370bde18cc03580fd81fa20ca035cd370bde198c03540fd84ae07cc6ab882c81f301d406c814f014630bc00980dd01f101ae090806a81f3046402b8d370be217bc30f8633007e03f413482390416216407c881e81fb08cc115885881f3151c63440dd82a20bbc12940d9829e223c62486630bde004c3fe8d371089028e05180cf829e221a051c14f0146054443340bf82a2004c41c40a380ea04bc0a780a301e634dc2f685ef0d4a18cc331803f1892223c08c80bf0aee0f2412d8d9507d60c2428b8511068a0e7c18b822910a502fe13388348147) (q (ReplayFast.packedGroup 6 0x7e421f405187960ee2027c215134500260e28008806707e426a402b83f2067a00bc017001220aa014cb190219004e03d828700820b4c15d82d880170cd4143844080130024019802900160f2c00b804f0162004c1f5866310ea17bc5e283b5050e0d9c13a401386520644210400b8012005c1e58013009e002c42288930b822f52005c04f001200cc00b80290016004c1e580b1108a21d4028888f0056312444b86630b4634bc5af4051876a09e4331839a809f002c1228017112900ce0058157002e1ff2004c009002e2032014c029002e221a014c0170016055c0048013101a21143fe80eb0021005e0ad800a80230f2c226400b80660044415801700220144009800b0052211402786350c5e081c43f404f83e600fc418881d07620a0a01bc3c505bd00a600b804f00a2002c1288011079600a4009889506f620741948c3f090e00da028c029002221d2027c00b098e002400583c5009e0944014801110220acc1bd404f8052002400888068077125c26085bd0d0500a601480338022219a014c029002220aa014c029002f005c008803304b20f2c00986610cda2f042e48143015e00ec6ab88448077004c423881f007e004c4238859158e03f2019c3cb07d100a6019803b07b614cc01482d10696064c0898076805300cc01d8533002200a444a80110016004c422888709ce0cdc64b881d06c60a0a01dc0170026002c0088033108a325c40e82c507960a0c218822d055900de03f81bf05b100ce0088033111e00a4005801307c616bc4228897006e03dc691895506820adc2878b2915f207fc5ac40378052005c008800b112a221c27380a1066e1a6c6758282806700a400b83cb00220bac44b802b112900a6014801102e2325a014c00b0022005c09a8053112d005e0088009101900460aa800a801b099413089b0801700ec0978033001602bc0048013084e0144006844508160fac09f823d04ca09743308663019e19242f7803700ca005c4c5898705b60c94010861906fe2642006c03310ce004401d80330026275450f8a331aba289403780330076004c4ea801114663574512805700a20024213800b015e102c1f5825d04c2198c4fa89ab178a010c05b80b917aa00a40b1800d14610046027805700a200cc00484270076002c057801313aa287c0088329065e283c03d80a701322892053c06b1a6e28c42f681711782309c4d5401188160fac1308663135617bc69b80111449026614382d305b2028c15d40578066015c433406f86520cbc0c88a0e80af01440198009084e00ec00580af0026275450f8a3504ca029c2058139026e34dc197808f01c228941f38a0e80a300cc05d404f8012305a01dc8b7006700241f18161001600cc0578d76806700ec0198009122a235c07f8074808704440e040338076002c004806f0012235c0048013006623bc02180510c6618d42f78bc50c5e04dc09c8d3701c2023c027891712222f5462489190212244a028c009122a0f1c1f48013001202dc01988ef007e010c05c866300a217bc0b18139011e0f9c47e88cd121a008403c80991242033402b40438026002447780430c6618d42f7862f026e04e469b80e1011e2454027c3c701ce0faa021c013001223bc004803f11fa0b1446640338012004c477845b006624b412d8043009d039e197891d07ce2432027cd57125100ce004845b002623bc021803f08b6245449688fd119a00cc23284cc8077013c1e5800b015e09640a185ff0d5e2f043188013115e00fc6ab803b114e039c078c25f058a231a073c03b04be232c2478c5481c701ec204400b80120f8c0058160814f17b42f780c1014d00ce09783eb0cc619b42f785c9026e00cc09c40dd94360b0c4d740d981b226a45088c270bf22f5206cc3cb01520cbc0f889ac81a328844d780a91425033e21d8a1d08ba288a063c26308bd03065e086a5071902fe6bd81e51b2502f619889dc8123239410388e680af0cbc1fb401d91ce244c01f840111ed003e09b813901c2023c06b806d00e604a4607801c8017002c05e83cb001e01161f48661178212ec4d5400b817e02f41e5800f07d2198c2f7800b1326005e6438a188017002c05f80bd07960fa43318bc50bde003c00b801313aa04e409b808f01c200445198bd51462015c00681bc80230f2c1f486610c422f041dd8109146228ac15889f506be255a006c09d0a6a0b140088073051e003406c400b817e02f40ed800f002e0d5c1e583e90cc617bc3308bc1002627543bf8993146a04e409b80e701c609946118c1d1a563244048804b008a002c1908c79070213441a440bf801e22da05ec009001e241205dc009120902b65288a4101a626d2051c07b066a0a1c169834b07b6348c14f80f100ed02261e58a7d09fa10b2038c32f13cd015e1a582b4808301ec14383351a460b4c14f8162803f198c235400f8082003c0568259079602241f48d830cc6040c2f78137003e015a007c041002e01c41e583e90cc619b42f785c90112003c02bc01300ad01c6004801311de013c46b890f0256321c2f786330cc600fc62488fd00422482020c07104b20f2c1f48d830cc6028c08185ef008204dc00fc0e1025a007c03c893080e301c4056c00900dd01c603883cb07d219b42e480a30082003e01f801f001e2622051c013015a22ba038c0170176002400988ef113e) (ReplayFast.packedGroup 6 0x310409b857d03ae038426d83751b2e0a24018848719a215bc2d781010b1a127a03ac019053a01ac319866300ea0fac1e2801c80d7005c2f78bc500a73104029813680c7053c031801680a715f46038cbe8053014c0a789050016005400b806b049e00a41e382110066246402b88e71aba2442014c01700d6093c00a88df00fa1074014892b1aba0df448e407d81ce095c1f580c1125501ae00a801711be095c48a8075048e23bc0608063849e24aa029c14f120a053c22888df099e308c49640498cda03042e4803f12a100360fd806e8017056c04c800b002e018c00a800d00162ee40058a31002a01241e583eb0cc617bc3308bc100c600de5dd81a1026d00361758335048e014c4f7400b82b600dc00680170132012403183e3048e16cc0358335001612e42018bb480d727541e5844507d6198c5e280ba806f005c0358247002a018c03d8037009101ae0248017001a09641e582a7004900de12c8037062608c44e7404982b6053c494814f120a01ac00b814f00920264123807e809301ac00b800d029e018c00a807d0092091c47988e306fa001c2dc80908093012400a8017029e08ec010824711d623cc62486630bde2f1462081370afa34c465f4049802e053c123804880fb01ac0a7824b11dd01ae0a78905029e00541f1823300d6026404185b3019e020448f83d711f1002e03d80a5013a002c009807c8103026404183e30b66033c0a78063019a028c04040838132053c045892c8103245447e808300e9014e52e8a8503223574539400d82b6003451880cb001a29ac029840f0101032e00689ef001a032c518800d14d60054040800d00c6005c05980f5184e0b0c6bd8a850bf6297419485ef096634dc34b828714e5032e00689c48183198c661866c81030034060407784c2322c05989e6801b003410a8077006609841e5806300f6005c04089e3014a0cd405bc2a701ad020616189e680ff239c479840711d101de006814f016d00a603288ee8023004413f8d82801b056c014808100c6003400a806b00f600dc512809900ee01fc19a80a3032228b203fc3cb00fe11140f8408182b6018c014801500f600dc4d5407f81ba288203bc2610646132c645403784b201da014c15b00c6053c46f8905002a01ac48e801504ae355c31985ef026e038431a862f0466341404783e708d500360ad8081001a085401989f301a6279a006c081001a01fc51a8081001a00dc03f8015002e093c014407f802a018c03d8076806f0204006803700fd0206040848d029e23ba040c0810196053c48240cb81320bd4050c14f12550206065808104c60282065c14f08a102860a788dc8103053c48540298102034c3bb8029144102063a08029135d01fe00682f1191626c40598a2280ef08cc189404991e6012447a406381022934040806300ee02640ad807f0142283c0ed80150012039452740a180fe283c00a806b04b208cc05080f1062602bc0c040a1879609641954063810229340508015010202640ad80cb042a09840318a4e8197032c06c8a12819707e406540f584c20f2c61380b30bf634bc6bc40d981b22832078c069006e29140108a4881a328fc4d982c31471028603f808182b6005405080170102053c06885f503b6002412780f11462039454240f194622a1421583e88143056c00b814f01a2028404080d1002e053c2fa8917065e0fac33685c9120e00fc47f823b119903460ad80d101ea03dc1e583e90cda172400b824701e103de07a808101a2026400a8017001208ec0ed80f7048e275207bc0e512f103d6068809907960fa433685c90cc62f145ea8419146503c64ea8007139d03460ad8017029e0344073c24711dd034603b814f0132034407382bd09c6240c19b88f681cf242448c890104660d4a068c3e30b66033e0a78c29019b24ac19189208103056c0668081138a02a453540cd810203060a78928810302040fc848c810300540a780990182032c04089d481970f2c1f4866d0b92322412c823300c627c2060c9051256113c17a88ee81030f2c1f48663178a2f54068407782b601dc5288077149a01dc00b8a0f0092093c527407f829e243203bc15b00fe01dc0a78a35010224b203fc15b00fd029e1e4820080ff01dc053814f079224a403f80c107d5029e03b83c9029e0fa4330809914c2022e4828049125501de0ad8077150e01dc04c8015002e053c51a8451014e022c0318a88814f114411982f501960f2c49540778132005403b814f146224a40538215018e29aa053c0a701830cbc535407787920fa433080c1029e0854113807681830f241f4866d0b92198c5e28d5901772f54519407787920fa433685c9120a01dc05bc4d511dd029e1e480bf07d610ac4e540a1848e23c2045c24711e901de2288d5680df098c2bb81de802b056c0aa88b700ee053c44f8099119201a40458015117a028403788ac814322fc103866d0b9200fc05b4015802a22b445f8c27015217ec45d8bc5066a028200ac069118e0f2c05388c100ae230c00a80b781e2229a053c04d09ce230c19b825f023e3472045c14f113e01dc04c88c91196022c1e5807f07d6122445f8329065e030445d869b01430d8405088c08133093c00b407f94c2198203bc065115d01be16188be80cb091c00b406180c20b4a02bc3db06960b44089811d00ed003612c800c80a7)))) (q (q (ReplayFast.packedGroup 6 0x422988950646224a007c243002d002e443822f10ad00160ad8001800a005c0008015049e091c5198a251aba2752002c00b002e004400280a500450016008807b0016005c0028001003a0f2c00a800f088a0fac33185ef178a310409b857d048e075c07084db014e365c1ba8a35051234c42438d47006a15bc0f3849f0201004600b8005000200741e580150022003c031866307d600a450f4011802e000400e83cb002a112c1f586630bde2f14029800f8002002600b824f14650016000801d07960112001c00309b614040cb857d02ee1a6c2b8846905e5000600e83cb0016005c007800505d602941278019048e00041948b6904b20f2c5dd8143020602bc008400183b60f2c00a8017001235ec1f580af0cc2198c3368013178217bc2e48bbb027204dc6448027010a32342eb80010eba08b401287728033002400a801d001e00141758017049e006412c801f00fa00ac01c80410066297c6ae89e6805708544e3802b1aba26e200fc01d00120054007800505d6005c005824f00320ca40528057006e007c01c804104b2298c62480c1048e01da020c0a901ea091c4ef403994da02a452740378652271c0c889bb00570cbc4da401984b20f2c0978d7b07d619843318bc10bde2eec09c8137004e021464685d7000208fc2ba8749184e1eba002c00b002e00140158329003201ec25684871966351c01c819b05ae2fd429985eb031a15ba015c00b000a0f2c00a83e31af60fac05786610cc62f042f78bbb027204dc081808f01c20d9419c801181ae01e468e8d06800b026400a8005006e00440158041006601fa020c0411aba03d4068833114a5010610a8d5d01a20cbc4dc4037800a0ca4005801900f612b42438d4705ae2fcc01081aa800b02641e5801500120f8c6bd83eb00d602bc3308663178217bc5dd8139026e040c04780e106ca00dc61389650672001201bc6630bde04dc10a801301d626fa008c3cb002a00dc02383ea801f007412c80150796005c004801103b6003c17580a5049e0104194804900f602da024c009002a076c1e5804900260fa2024c017001200540ed82eb049e01041e583e904b20f2c3308663178217bc5dd8143027204dc0258085004e32342eb85df000202d41978798808309641e5812f1af60fac330866300262f042f78bbb027204dc0428027191a175c06d8000801f005c007801d07960054005804900f600dc1f58329008100de3308663178217bc01b404987c6026419c80190b5e2e72015c461147a0cbc52b401384b203040724011803a004400e800f002601241948017014a00541f180c5013216bc030802b1aee02bc00580d702d601e403685bb034e15c2030c0ad065e297c10289e680930bac12c8015079604bc0048d7b07d619843318bc10bde2eec09c8137010a009c64685d7000208fc2bb87de8027004c023c00b003201ec1948017008312b401cc17f09d62f8c0be8296802700541e583eb0cc2198c5e085ef177604dc08180e106ca00541e583eb0cc617bc09c808f0cda172464481370cc22f046bd80af07c60ce406b80790026085405f83e4802704bc07581fb12da01bc49a400f803a002c00b8013069600e400780a5060e02740208401008e0ca4024806d00e6080c0b1821f01bd012604e834b01ae02e4101816305fd011e00b824f05d609641e58015001235ec1f586610cc62f042f78063177604e409b8103010a0384013812d191a01e42eb80490eba0002007c013001600741f1800f065202642d784ad0032334403c848717c60db416b83f30ae100e6009801d0016005c1f18039076a03140f183bd008e02642d783290ae215b427a81970786119c056839702523372023c01507960fac331809904f2271c05f8a888073007401c801180f6096400880148073006404c806a803f01ec00f4013803a02641f1813d07c2005c03a80a500c202742d780390652011c03d801301ad011e1f1813d07c2005c01c8329048e027404c8213008e01e411d8cdd14a2291c68789fa808f005c01c83290016011c2808071014a0ed4036807302c6062c23a81d905f607da038ccdd12b5018600b8075014a0f8c00e813d07c200e4194807100f60a1c071806101ad01c600e83e3027a0f8403a8039003a026400b8081015a091c0384081802a02b4044832f189210ac5364039802e02941758259002a0f2c09780091af60fac05786610cc62f042f78bbb027204dc081808501c2009c04b812d0bae1774036807301aa000433f809f08ea1034202823f069e00e42558a9680eb0074005800f06520064256807b00e901fe03f89e1065e276a03fc32d0179003e00583cb002a35ec1f580af0cc2198c5e085ef177604e409b8103011e0384096836500e6035403f808d001d01fe1d583a503aa365a03ec07b002101ae1e5801507d619843318bc10bde2eec09b810301c204b41b2807900d6257c4b480a9127501d624381bb17e60b5a014c32f141d008e03d8335003f0a1c0118503061e073c27a81b6803b053c4828029003e007400b824f0142005c0a7824711de00540a78d5d1239007600b824f014200540a7800b06fa107403186330cc60fac1e283c7048e0072031c3b5013a17bc5e28c4104ea0d3c1b380311812303200fc015002e053c0058063003e091c48e8d5d11dd007e03a801f0af2005c1f185ef178a) (ReplayFast.packedGroup 6 0x6c42b822d0276223c00e803d110e0094127882a804b08b40fa81c6803b001c44a80170016225c00d885710ce08b409d888f001e1ff41ea82590206049c0a0827b037217ea00dc007112a003c3fe800b112e006c443824f02e620ac43a845704da17b440e88311782350a00dc007112a003c3fe800b112e005c69b85ed178234ac081824f1056207400d8cab1061006e0f98866800f003c3fe800710cd002e006801b111e002c25488928017006c447886704b2005c006800f0ffa0bd444a859d18520104005401b801a219c12c8017001e1ff400d889305ea08cc02e8169112a215c443859d049e20ac64b8179196221d200dc00d07b2005c10b85a110ae0b2428b8594802f008c006824b112a005c4338159000e1ff200bc15f0019001e00b825904ce001c0068d5d05ea221c449801b112e0f646278857007e11b4319830b111d005e01180490046096413380070bf618cc64480290282050c0578025112e0074218881d048e005a012c5fb04b218cc014814102061aa413380250b0e03a428b822910ad0076081800d1852215c0748219043a14cc2b88b4f072e00745ff402987a621fa003c00d0052225c2d085a51126219c0348023009617ec319800710ae207462f888f079e0d7c1238c968097003401488970b42224c2d2886700d2008c024c5ef178a04e42bf81d3048e20aa014c579001a00a42d480258036221c6ae802310ce091c415881d192e11f46a288568037219c0068025111e343c42b801b004633ac2f686310d3604dc2fe8c8880370034012888f1a1e215c00d8cfd048e0c546a28c968053161444a800d0b56224c0248887004a223c17c824100510126583869b178a1a940768b0110ad011e02382470045011e01f802f04760052022c1550055004e01d80128087053c01b404186960ecc02d402982be00a2000c0011a1900ee00080948073000453c40378002249201ac001133d00ce0008a6680630004538402f8002280a013c00114fd009613283d506161aa42fd8b030282145c24d40238046211200fcdab1a7a15f200ec48702ba207200cc001145e000e000815d012a2a04000800302ba00740a788c514f2249400089eb08da280c00083850002299c4f580551385000e000815d012a2a04000800302ba23144f58d5d14e1000e000815d012a2a04000815d029e332c00c801d012a24944628a7913d6296c2d78a8300a2343c1be86b11406292c2c48003097a078c4cf81f300650066000801d02ba02540138a810002053c6658025003225344ba8575025e0f4405880350d623414017826919de31fc18e8c3b012607f431884590062129425184df0c56059c0e14019803200044ba40198002053c66583d1003e1ac42c48031006e00040a78ccb0162249400c80aa806f000449b4031800212fc4b1401f800202c41e8804306ae27a447689e51306032400f857f0afa013c25084db19d633242f681a3026e026c07081d900620dd2012c001012a01e4012803713da29ec493846d140900de0008ccb07a200d43588c3b0a2e0fe4000857d066e12dc47d4035800227a44768d0f139900960008a830002332c1e880290d62162425e8c5b1a1900660008d2f0bf624bc01280af003100ce1e68577025e09c40588bc10d4a34ac6488b0318aa148c1c0839f010e0c8401d401f8aea0f3c09882db16421aa435686af0c3217142ff801e805700044624029800227aa00ec001003a057453f401d80020074014815d150100a6011815d029e00041198bd50d4617246448924804f00040ae88c4804700040ae89ea803f0f340a284bf01660a8200ec00102ba025200cc2cb1979005e5638c96802b00044b8401380022a02008c0011385003e0ac800d80022242004c00115050016517800180ca001442280050132002400b8243001a000462486610d4a003c5628663002234bc10d884c8023003462486610d4a003c5628a06801f005c121800d189219b42e4801c8003000400683c507d219843528ac504bd000600683c50032000445983e90cc219b45e085c9197200fc4504009801e004404c8013001a31243318009002a21ac12d8c23097a316c41040138022006400487f304b6308c25e8c5b0fd5004604c8011001a3124331800107c622746978012803b0004061802a802b34bc00083e3002716bc5af4011803200a2006c017000a114a004c0051062009c0118011002603cc004801301e600441318017000a114c006801d009a007c00a80c11891005613187f9097e2c8406385cd0d5200543fa401f8ff621f425f81d0803b001400f400d800a0f2400e800d02c900763fc82a90fed00261318005003a218c3f984bf018e173442f8329083e0644004400d825e098c33086630cda17bc2e48137001a09a200ec005002e114c3f9801d10c900ae000800510d900a600088ca80230014008401d803a34da013c1510025008e0a68013800a004a00ac329058d004e40684c91061004644b800180ca0014422800f0002005c0098011002a093c011802900be225400b8453009a0f14443885704aa009a014c023002e003c000824f112a005c229804d078a221c4188257004f016406083ea8047003c00080190ff9007e04c8894802b001400a401d8bde0e82008c017049e0042009c005002600661268016802b003c4334013801e305a008c017001e)) (q (ReplayFast.packedGroup 3 0x5c01a8d290c62011a000c0070002053c01b80b3006500060ed8001000e010c5928008801b006c00f800f008a004c01d801f006e006c0028259001a008c09a8d5d05ea0064018802718a60bb429d802117fe0b2c0164025848e00d2006c00700360034002401f829e001a00ec2ad07a600ca00dc15b000d003e0078160802f096c17e831d0c66136c5e2801f0ae5003600a81dd0017091c00881f30069001e003880d02a60032003c00d02be005c00688670016225c1ea800f0ffa001c449823300ce0ab418282b9111e040c28b838b110d001e0068007112a169c0038895001e1ff400588970aee219c12c8017001a) (q (ReplayFast.packedGroup 2 0xc0118005000200340178231004e005403c80ef0016004c006802f048e00d41388bc1197200e42f584d9031d000e00d8045000a07e40098001026a000c0a7803700d23574013803105a2040c006802f045a0072000c00900020044003803b003616bc0aa8013000a053c01b800d005e00ac1d7802708fa) (ReplayFast.packedGroup 1 0x1c0ae8007029e004c0aa802b0006008c00d8005001a00bc12a800118fe34140e980248003006c0aa80370056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19410 : (runProg 6 (evenMask 217) (s19410,get4 s19410 0) p19410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h56 h64 h76 h80 h92 h94 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19410 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4766 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1322,(R (R Z5689 u56 56) u120 120),Z1322,Z1322⟩,(R u49 Z2492 49),Z3467⟩,⟨⟨Z190,(R (R Z4880 u8 8) u103 103),Z190,Z190⟩,⟨Z1727,(R (R Z5864 u56 56) u120 120),Z1727,Z1727⟩,Z2668,Z3823⟩,⟨⟨Z510,Z5256,Z510,Z510⟩,⟨Z1962,Z7310,Z1962,Z1962⟩,Z2986,Z4208⟩,⟨⟨Z923,Z5432,Z923,Z923⟩,⟨Z2205,Z7770,Z2205,Z2205⟩,Z3195,(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4797 u8 8) u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1380,(R Z5730 u103 103),Z1380,Z1380⟩,(R u113 Z2513 113),Z3572⟩,⟨⟨Z285,Z5072,Z285,Z285⟩,⟨(R Z1812 u103 103),(R (R Z6772 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2734,Z3878⟩,⟨⟨Z551,(R (R Z5299 u56 56) u120 120),Z551,Z551⟩,⟨Z1993,Z7535,Z1993,Z1993⟩,Z3012,(R Z4280 u20 20)⟩,⟨⟨Z971,(R (R Z5504 u56 56) u120 120),Z971,Z971⟩,⟨(R u109 Z2313 109),(R Z7811 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3296,Z4596⟩⟩,⟨⟨⟨Z87,(R Z4831 u8 8),Z87,Z87⟩,⟨(R u94 (R u93 Z1527 93) 94),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u113 Z2549 113),Z3656⟩,⟨⟨(R Z349 u103 103),(R (R Z5174 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1842 u44 44),(R Z6877 u64 64),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R Z2810 u56 56),(R Z3999 u8 8)⟩,⟨⟨(R Z747 u16 16),(R Z5349 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7605 u44 44) u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3041,Z4377⟩,⟨⟨(R u29 Z1051 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z2381,Z3331,(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4850 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1567 29),(R Z5823 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2591 49),Z3758⟩,⟨⟨Z459,Z5234,Z459,Z459⟩,⟨Z1894,(R (R Z7130 u44 44) u108 108),Z1894,Z1894⟩,Z2958,(R Z4047 u8 8)⟩,⟨⟨(R u80 Z827 80),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R (R Z2158 u44 44) u46 46),Z7733,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3079,Z4471⟩,⟨⟨(R u24 Z1154 24),(R Z5617 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R Z2433 u103 103),Z3385,(R (R Z4719 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4776 u8 8) u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1329 u30 30),(R (R Z5704 u56 56) u120 120),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u49 Z2497 49),Z3493⟩,⟨⟨(R u65 Z221 65),(R Z4886 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1752,(R (R Z5871 u56 56) u120 120),Z1752,Z1752⟩,(R Z2675 u120 120),Z3847⟩,⟨⟨Z529,Z5266,Z529,Z529⟩,⟨Z1969,(R (R Z7355 u44 44) u108 108),Z1969,Z1969⟩,Z2991,Z4228⟩,⟨⟨Z932,(R (R Z5450 u56 56) u120 120),Z932,Z932⟩,⟨Z2229,(R (R Z7779 u44 44) u108 108),Z2229,Z2229⟩,(R Z3235 u64 64),Z4556⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4805 u8 8) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1409 u89 89) u92 92) u95 95),Z5736,(R (R (R Z1409 u89 89) u92 92) u95 95),(R (R (R Z1409 u89 89) u92 92) u95 95)⟩,(R u113 Z2518 113),Z3585⟩,⟨⟨Z297,(R Z5087 u20 20),Z297,Z297⟩,⟨(R Z1817 u103 103),(R Z6847 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2754,Z3882⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5307 u56 56) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z2030,(R (R Z7539 u44 44) u108 108),Z2030,Z2030⟩,Z3023,(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨Z986,Z5532,Z986,Z986⟩,⟨(R u109 Z2319 109),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3309,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4836 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z5777,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u113 Z2553 113),Z3680⟩,⟨⟨(R u80 Z384 80),(R (R Z5188 u56 56) u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1850,(R Z6958 u64 64),Z1850,Z1850⟩,(R (R Z2836 u103 103) u120 120),(R Z4012 u8 8)⟩,⟨⟨Z768,(R (R Z5355 u20 20) u103 103),Z768,Z768⟩,⟨Z2107,(R Z7626 u64 64),Z2107,Z2107⟩,Z3045,Z4413⟩,⟨⟨(R u24 Z1098 24),(R (R Z5583 u56 56) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R u45 Z2385 45),Z3339,Z4691⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4856 u8 8),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z5831 u103 103),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u113 Z2605 113),Z3762⟩,⟨⟨Z477,Z5240,Z477,Z477⟩,⟨(R Z1920 u103 103),(R (R Z7152 u44 44) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2967,Z4140⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5395 u20 20) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2179,Z7742,Z2179,Z2179⟩,(R Z3099 u108 108),Z4492⟩,⟨⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z5638,(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3427,(R Z4751 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4782 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1360,Z5714,Z1360,Z1360⟩,(R u49 Z2505 49),Z3501⟩,⟨⟨Z255,(R (R (R Z4894 u8 8) u56 56) u120 120),Z255,Z255⟩,⟨Z1758,Z6007,Z1758,Z1758⟩,(R Z2679 u120 120),Z3857⟩,⟨⟨(R u76 Z541 76),(R Z5285 u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1974,Z7492,Z1974,Z1974⟩,Z2995,Z4244⟩,⟨⟨(R Z957 u20 20),Z5458,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z2236 u108 108),(R Z7795 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3254,Z4568⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1420,(R (R Z5747 u56 56) u120 120),Z1420,Z1420⟩,(R u49 Z2525 49),Z3614⟩,⟨⟨Z318,(R (R Z5134 u56 56) u120 120),Z318,Z318⟩,⟨Z1822,Z6857,Z1822,Z1822⟩,Z2777,Z3886⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z2041,(R (R Z7549 u44 44) u108 108),Z2041,Z2041⟩,Z3030,(R Z4310 u20 20)⟩,⟨⟨Z1025,Z5541,Z1025,Z1025⟩,⟨(R u109 Z2357 109),(R (R Z7828 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3315 u120 120),(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4840 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u94 (R u93 Z1536 93) 94),(R (R Z5785 u56 56) u120 120),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u113 Z2558 113),Z3708⟩,⟨⟨Z392,Z5213,Z392,Z392⟩,⟨(R Z1865 u108 108),(R Z7008 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u49 Z2907 49),(R Z4026 u8 8)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5361 u20 20),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u109 Z2121 109),(R (R (R Z7690 u44 44) u92 92) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3049,Z4431⟩,⟨⟨(R u24 Z1108 24),Z5599,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u45 Z2396 45),Z3355,(R (R Z4695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5843 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2615 113),Z3773⟩,⟨⟨(R u76 Z489 76),Z5244,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1937,(R (R Z7208 u44 44) u108 108),Z1937,Z1937⟩,Z2972,Z4172⟩,⟨⟨Z900,(R (R (R Z5408 u20 20) u56 56) u120 120),Z900,Z900⟩,⟨(R Z2184 u108 108),(R (R Z7749 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3103 u92 92) u108 108),Z4504⟩,⟨⟨(R (R Z1200 u85 85) u95 95),(R (R Z5648 u56 56) u120 120),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,(R u80 Z2470 80),Z3454,(R Z4756 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4791 u8 8) u20 20) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1368,(R (R Z5721 u56 56) u120 120),Z1368,Z1368⟩,(R u113 Z2509 113),Z3521⟩,⟨⟨(R Z273 u8 8),(R Z4901 u8 8),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1765,(R (R Z6643 u44 44) u108 108),Z1765,Z1765⟩,(R u113 Z2708 113),Z3868⟩,⟨⟨(R u76 Z545 76),(R Z5290 u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1984,(R Z7520 u92 92),Z1984,Z1984⟩,Z3005,(R Z4261 u20 20)⟩,⟨⟨Z967,(R (R (R Z5484 u56 56) u103 103) u120 120),Z967,Z967⟩,⟨(R Z2240 u108 108),(R (R Z7800 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3263 u95 95) u125 125),Z4581⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4827 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1473 29),Z5754,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2529 49),Z3620⟩,⟨⟨Z332,Z5147,Z332,Z332⟩,⟨Z1830,(R (R Z6866 u44 44) u108 108),Z1830,Z1830⟩,(R Z2784 u120 120),(R Z3984 u8 8)⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z5336 u20 20) u56 56) u120 120),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7590 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3034,Z4332⟩,⟨⟨(R Z1038 u88 88),(R Z5559 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2362 109),Z3320,(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4846 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1556 29),(R (R Z5798 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2586 49),Z3724⟩,⟨⟨(R u1 Z408 1),Z5219,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1870 u108 108),(R Z7030 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z2942 u89 89) u125 125),(R (R (R Z4035 u8 8) u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z5374 u20 20) u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z2144,(R (R Z7711 u64 64) u92 92),Z2144,Z2144⟩,Z3056,(R (R Z4455 u56 56) u120 120)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z5606,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R u109 Z2411 109),Z3373,(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4874 u8 8),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5853 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2651 u20 20) u56 56),Z3810⟩,⟨⟨(R u76 Z499 76),Z5251,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1951,(R Z7271 u64 64),Z1951,Z1951⟩,Z2978,Z4184⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5413 u20 20) u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z2188 u108 108),(R (R (R Z7753 u44 44) u64 64) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3158,Z4527⟩,⟨⟨Z1307,Z5662,Z1307,Z1307⟩,(R u80 Z2477 80),Z3460,(R (R Z4760 u8 8) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4767 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1323,(R (R Z5698 u56 56) u120 120),Z1323,Z1323⟩,(R u49 Z2493 49),Z3488⟩,⟨⟨Z194,(R (R Z4881 u8 8) u103 103),Z194,Z194⟩,⟨Z1735,(R (R Z5865 u56 56) u120 120),Z1735,Z1735⟩,Z2669,Z3824⟩,⟨⟨Z512,(R Z5260 u103 103),Z512,Z512⟩,⟨Z1963,(R (R Z7313 u44 44) u108 108),Z1963,Z1963⟩,Z2987,Z4216⟩,⟨⟨Z924,Z5438,Z924,Z924⟩,⟨Z2209,(R Z7775 u64 64),Z2209,Z2209⟩,(R Z3205 u125 125),(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4798 u8 8) u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1383,(R Z5731 u103 103),Z1383,Z1383⟩,(R u113 Z2514 113),Z3575⟩,⟨⟨Z286,(R Z5075 u20 20),Z286,Z286⟩,⟨(R Z1813 u103 103),(R Z6817 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2742,Z3879⟩,⟨⟨Z557,Z5302,Z557,Z557⟩,⟨Z1996,Z7536,Z1996,Z1996⟩,Z3016,(R Z4288 u20 20)⟩,⟨⟨Z979,Z5516,Z979,Z979⟩,⟨(R u109 Z2314 109),(R Z7814 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3297,(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4833 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 (R u93 Z1528 93) 94),(R Z5766 u103 103),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u113 Z2550 113),Z3665⟩,⟨⟨(R Z350 u103 103),(R (R Z5179 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1845,(R Z6931 u64 64),Z1845,Z1845⟩,Z2828,(R Z4002 u8 8)⟩,⟨⟨(R Z748 u16 16),(R Z5350 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z2082 u120 120),(R (R Z7613 u44 44) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3042,(R (R Z4405 u56 56) u120 120)⟩,⟨⟨Z1065,(R (R Z5577 u56 56) u120 120),Z1065,Z1065⟩,Z2382,Z3333,Z4683⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4851 u8 8) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1568 29),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2602 113),Z3759⟩,⟨⟨Z465,Z5235,Z465,Z465⟩,⟨(R u109 Z1905 109),(R Z7136 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2959,(R Z4048 u8 8)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5392 u20 20) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7734 u44 44) u108 108),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3080,Z4476⟩,⟨⟨(R u24 Z1155 24),(R (R Z5621 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2435,Z3413,(R (R Z4720 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4777 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1330 u30 30),Z5708,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u49 Z2499 49),Z3495⟩,⟨⟨(R u65 Z233 65),(R Z4887 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1753,Z5995,Z1753,Z1753⟩,(R Z2676 u120 120),Z3852⟩,⟨⟨Z531,Z5267,Z531,Z531⟩,⟨Z1971,(R Z7369 u64 64),Z1971,Z1971⟩,Z2992,Z4232⟩,⟨⟨Z933,Z5455,Z933,Z933⟩,⟨Z2232,(R (R Z7780 u44 44) u108 108),Z2232,Z2232⟩,Z3237,(R Z4557 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4809 u8 8) u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1410 u89 89) u92 92),(R (R Z5739 u56 56) u120 120),(R (R Z1410 u89 89) u92 92),(R (R Z1410 u89 89) u92 92)⟩,(R u113 Z2520 113),Z3589⟩,⟨⟨Z298,(R (R Z5098 u56 56) u120 120),Z298,Z298⟩,⟨Z1818,Z6848,Z1818,Z1818⟩,(R Z2757 u56 56),Z3883⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5308 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z2031,(R (R Z7546 u44 44) u108 108),Z2031,Z2031⟩,Z3026,(R (R (R Z4300 u20 20) u56 56) u120 120)⟩,⟨⟨Z988,(R (R Z5538 u56 56) u120 120),Z988,Z988⟩,⟨(R u109 Z2322 109),(R (R Z7824 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3312 u120 120),(R (R (R Z4636 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4837 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 (R u93 Z1533 93) 94),(R (R Z5779 u56 56) u120 120),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u113 Z2554 113),Z3684⟩,⟨⟨Z386,(R (R Z5189 u56 56) u120 120),Z386,Z386⟩,⟨Z1856,(R Z6970 u64 64),Z1856,Z1856⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4018 u8 8) u103 103)⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R Z5356 u20 20),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u109 Z2110 109),(R Z7629 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3046,Z4423⟩,⟨⟨(R u24 Z1099 24),Z5584,(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R u45 Z2386 45),Z3341,Z4692⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4857 u8 8),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1659,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1659,Z1659⟩,(R u113 Z2612 113),Z3763⟩,⟨⟨Z478,Z5241,Z478,Z478⟩,⟨Z1924,(R (R (R Z7157 u44 44) u64 64) u108 108),Z1924,Z1924⟩,Z2968,Z4144⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2180,Z7745,Z2180,Z2180⟩,(R Z3100 u92 92),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R Z5643 u56 56) u120 120),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3430,(R (R Z4752 u8 8) u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4783 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1362,Z5715,Z1362,Z1362⟩,(R u113 Z2506 113),Z3503⟩,⟨⟨Z256,(R (R (R Z4898 u8 8) u56 56) u120 120),Z256,Z256⟩,⟨Z1761,Z6019,Z1761,Z1761⟩,(R Z2680 u120 120),Z3860⟩,⟨⟨(R u76 Z542 76),(R Z5286 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1975,(R (R Z7494 u44 44) u108 108),Z1975,Z1975⟩,Z2997,Z4248⟩,⟨⟨(R Z958 u20 20),(R (R Z5460 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z2237 u108 108),(R (R Z7797 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3259 u95 95) u125 125),Z4572⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4823 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1426,(R (R Z5748 u56 56) u120 120),Z1426,Z1426⟩,(R u49 Z2526 49),Z3615⟩,⟨⟨Z320,Z5137,Z320,Z320⟩,⟨Z1824,(R Z6862 u64 64),Z1824,Z1824⟩,Z2780,Z3914⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5325 u20 20),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z7550 u44 44) u108 108),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,Z3031,(R Z4311 u20 20)⟩,⟨⟨Z1031,Z5544,Z1031,Z1031⟩,⟨(R u109 Z2358 109),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3316 u120 120),Z4651⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4841 u8 8) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1552 94),(R Z5789 u103 103),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u49 Z2576 49),Z3710⟩,⟨⟨(R u80 Z394 80),(R Z5214 u103 103),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1866 u108 108),(R (R Z7009 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2921 113),(R Z4030 u8 8)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5363 u20 20),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u109 Z2122 109),(R (R (R Z7698 u44 44) u92 92) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3050,Z4432⟩,⟨⟨(R u24 Z1111 24),Z5601,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u45 Z2397 45),Z3357,(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4868 u8 8) u103 103),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5847 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2616 113),Z3774⟩,⟨⟨Z495,Z5245,Z495,Z495⟩,⟨Z1940,(R (R Z7250 u44 44) u108 108),Z1940,Z1940⟩,Z2973,(R (R Z4174 u56 56) u120 120)⟩,⟨⟨Z901,(R Z5410 u20 20),Z901,Z901⟩,⟨(R Z2185 u108 108),(R (R Z7750 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3104 u92 92) u108 108),Z4505⟩,⟨⟨(R u24 Z1203 24),(R (R Z5649 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u80 Z2471 80),Z3455,(R Z4757 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4794 u8 8) u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1369,Z5723,Z1369,Z1369⟩,(R u113 Z2510 113),Z3555⟩,⟨⟨Z276,(R Z4902 u8 8),Z276,Z276⟩,⟨Z1770,(R (R (R Z6651 u44 44) u64 64) u108 108),Z1770,Z1770⟩,(R u113 Z2713 113),Z3873⟩,⟨⟨(R u76 Z546 76),(R Z5291 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1987,(R (R Z7524 u44 44) u108 108),Z1987,Z1987⟩,Z3006,(R Z4263 u20 20)⟩,⟨⟨Z968,(R (R Z5490 u56 56) u120 120),Z968,Z968⟩,⟨Z2241,(R (R Z7801 u44 44) u108 108),Z2241,Z2241⟩,Z3291,Z4584⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4828 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1475 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2530 49),Z3635⟩,⟨⟨Z340,(R (R Z5153 u56 56) u120 120),Z340,Z340⟩,⟨Z1831,(R (R Z6867 u44 44) u108 108),Z1831,Z1831⟩,(R Z2786 u120 120),(R (R Z3986 u8 8) u20 20)⟩,⟨⟨(R u94 Z714 94),(R Z5338 u20 20),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z2078 u103 103),(R Z7596 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3035,Z4341⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z5562 u56 56) u103 103) u120 120),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u109 Z2363 109),Z3321,Z4663⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4847 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1557 29),(R (R Z5807 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2588 49),Z3733⟩,⟨⟨(R u1 Z420 1),Z5220,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u45 Z1873 45),(R Z7035 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2946,(R (R (R Z4036 u8 8) u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z2146,(R (R (R Z7713 u44 44) u92 92) u108 108),Z2146,Z2146⟩,Z3061,(R (R Z4456 u56 56) u120 120)⟩,⟨⟨Z1148,Z5608,Z1148,Z1148⟩,(R u109 Z2420 109),Z3375,(R (R Z4715 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4875 u8 8),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5856,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2652 u20 20),Z3811⟩,⟨⟨(R u76 Z500 76),Z5253,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1956,(R (R (R Z7277 u44 44) u64 64) u108 108),Z1956,Z1956⟩,Z2982,Z4188⟩,⟨⟨Z920,(R (R (R Z5414 u20 20) u56 56) u120 120),Z920,Z920⟩,⟨Z2189,(R Z7758 u64 64),Z2189,Z2189⟩,(R (R Z3179 u46 46) u64 64),Z4528⟩,⟨⟨Z1310,(R (R Z5668 u56 56) u120 120),Z1310,Z1310⟩,(R u80 Z2481 80),Z3462,(R Z4761 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4772 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1327,Z5701,Z1327,Z1327⟩,(R u49 Z2494 49),Z3489⟩,⟨⟨(R u1 Z195 1),(R (R Z4882 u8 8) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1737,(R (R Z5869 u56 56) u120 120),Z1737,Z1737⟩,Z2670,Z3830⟩,⟨⟨Z524,(R (R Z5264 u56 56) u120 120),Z524,Z524⟩,⟨Z1964,Z7314,Z1964,Z1964⟩,Z2988,(R Z4222 u103 103)⟩,⟨⟨Z930,(R (R Z5439 u56 56) u120 120),Z930,Z930⟩,⟨(R Z2210 u44 44),(R (R Z7776 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3211,(R (R Z4540 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4802 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1407 u89 89) u92 92) u95 95),(R (R Z5734 u56 56) u120 120),(R (R (R Z1407 u89 89) u92 92) u95 95),(R (R (R Z1407 u89 89) u92 92) u95 95)⟩,(R u113 Z2515 113),Z3581⟩,⟨⟨Z289,(R Z5083 u20 20),Z289,Z289⟩,⟨(R Z1814 u103 103),Z6840,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2751,Z3880⟩,⟨⟨Z564,(R (R Z5303 u56 56) u120 120),Z564,Z564⟩,⟨Z1999,Z7537,Z1999,Z1999⟩,Z3018,(R Z4292 u20 20)⟩,⟨⟨Z980,(R (R Z5517 u56 56) u120 120),Z980,Z980⟩,⟨(R u109 Z2315 109),(R (R Z7818 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3300,Z4612⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z5772,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u113 Z2551 113),Z3668⟩,⟨⟨(R Z351 u103 103),(R (R Z5183 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1847,Z6950,Z1847,Z1847⟩,Z2831,(R Z4003 u8 8)⟩,⟨⟨Z750,(R Z5351 u20 20),Z750,Z750⟩,⟨Z2083,(R (R Z7615 u44 44) u108 108),Z2083,Z2083⟩,Z3043,(R (R Z4406 u56 56) u120 120)⟩,⟨⟨Z1095,(R (R Z5581 u56 56) u120 120),Z1095,Z1095⟩,(R u45 Z2383 45),Z3335,Z4684⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4852 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1569 29),(R Z5827 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2603 113),Z3760⟩,⟨⟨Z466,Z5238,Z466,Z466⟩,⟨(R u109 Z1906 109),(R (R Z7138 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2962,Z4124⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2170,(R Z7740 u64 64),Z2170,Z2170⟩,Z3083,Z4487⟩,⟨⟨(R u24 Z1158 24),(R Z5627 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3417,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1351 94),(R Z5709 u103 103),(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u49 Z2501 49),Z3498⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R Z4888 u8 8),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1755,(R (R Z6001 u44 44) u108 108),Z1755,Z1755⟩,(R Z2677 u120 120),Z3854⟩,⟨⟨(R Z536 u12 12),(R (R Z5273 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1972,(R (R Z7370 u44 44) u108 108),Z1972,Z1972⟩,Z2993,(R (R Z4239 u56 56) u120 120)⟩,⟨⟨Z934,(R Z5456 u103 103),Z934,Z934⟩,⟨Z2234,(R (R (R Z7781 u44 44) u64 64) u108 108),Z2234,Z2234⟩,Z3242,(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4810 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1414,Z5741,Z1414,Z1414⟩,(R u113 Z2521 113),Z3591⟩,⟨⟨Z299,(R (R Z5111 u56 56) u120 120),Z299,Z299⟩,⟨Z1819,(R (R Z6849 u44 44) u108 108),Z1819,Z1819⟩,Z2768,Z3884⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5309 u56 56) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z2032,(R (R Z7547 u44 44) u108 108),Z2032,Z2032⟩,Z3028,(R Z4303 u20 20)⟩,⟨⟨Z1018,Z5539,Z1018,Z1018⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7825 u44 44) u108 108),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3313,(R Z4640 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4838 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 (R u93 Z1534 93) 94),(R (R Z5783 u56 56) u120 120),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u113 Z2556 113),Z3690⟩,⟨⟨(R u80 Z388 80),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1857,(R (R Z6994 u44 44) u108 108),Z1857,Z1857⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4020 u8 8) u103 103)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z5358 u20 20),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u109 Z2115 109),(R Z7631 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3047,Z4427⟩,⟨⟨Z1105,Z5593,Z1105,Z1105⟩,(R u45 Z2394 45),Z3351,(R (R Z4693 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4858 u8 8),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2613 113),Z3764⟩,⟨⟨(R Z483 u12 12),Z5242,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1934,(R Z7169 u64 64),Z1934,Z1934⟩,Z2969,Z4152⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5402 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2182,(R Z7747 u64 64),Z2182,Z2182⟩,(R (R Z3101 u92 92) u108 108),(R (R Z4500 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1198 u85 85) u88 88) u95 95),Z5646,(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3451,(R Z4754 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4787 u8 8) u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1363,(R Z5717 u103 103),Z1363,Z1363⟩,(R u113 Z2507 113),Z3505⟩,⟨⟨Z267,(R (R (R Z4899 u8 8) u56 56) u120 120),Z267,Z267⟩,⟨Z1762,(R (R Z6375 u44 44) u108 108),Z1762,Z1762⟩,(R u49 Z2682 49),Z3861⟩,⟨⟨(R u76 Z543 76),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1976,(R Z7500 u64 64),Z1976,Z1976⟩,Z2998,Z4250⟩,⟨⟨(R Z959 u20 20),Z5463,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z2238 u108 108),(R (R Z7798 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3260 u95 95) u125 125),(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4825 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5749 u56 56) u120 120),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,(R u49 Z2527 49),Z3618⟩,⟨⟨(R Z323 u8 8),(R Z5140 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1825,(R (R Z6863 u44 44) u108 108),Z1825,Z1825⟩,(R Z2782 u120 120),Z3922⟩,⟨⟨Z671,(R Z5333 u20 20),Z671,Z671⟩,⟨Z2069,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2069,Z2069⟩,Z3032,(R Z4312 u20 20)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5547 u56 56) u120 120),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z2360 109),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3317,Z4652⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4842 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1554 29),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2578 49),Z3715⟩,⟨⟨(R u80 Z397 80),Z5216,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1868 u108 108),(R Z7015 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2927 113),(R Z4032 u8 8)⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z5368 u20 20),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u109 Z2128 109),(R (R Z7704 u64 64) u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3051,Z4447⟩,⟨⟨Z1114,(R (R Z5604 u56 56) u120 120),Z1114,Z1114⟩,(R u45 Z2398 45),Z3359,Z4706⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5848 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2617 113),Z3793⟩,⟨⟨(R u76 Z497 76),Z5246,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1943,(R (R Z7258 u44 44) u108 108),Z1943,Z1943⟩,Z2975,(R (R Z4175 u56 56) u120 120)⟩,⟨⟨(R Z905 u20 20),(R Z5411 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z2186 u108 108),(R (R Z7751 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u45 (R u29 Z3115 29) 45),Z4512⟩,⟨⟨(R u29 Z1255 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2475,Z3456,(R Z4758 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1370,Z5724,Z1370,Z1370⟩,(R u113 Z2511 113),Z3564⟩,⟨⟨Z277,(R Z4903 u8 8),Z277,Z277⟩,⟨Z1788,(R Z6730 u64 64),Z1788,Z1788⟩,(R u113 Z2719 113),Z3874⟩,⟨⟨(R u76 Z547 76),(R (R Z5294 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1989,(R Z7530 u64 64),Z1989,Z1989⟩,Z3009,(R Z4264 u20 20)⟩,⟨⟨Z969,Z5497,Z969,Z969⟩,⟨(R u45 Z2302 45),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3293,Z4588⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4829 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1476 29),Z5759,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2531 49),Z3639⟩,⟨⟨Z343,(R (R Z5161 u56 56) u120 120),Z343,Z343⟩,⟨Z1834,(R (R (R Z6868 u44 44) u64 64) u108 108),Z1834,Z1834⟩,Z2787,(R (R Z3988 u8 8) u20 20)⟩,⟨⟨Z724,(R Z5347 u20 20),Z724,Z724⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7598 u44 44) u108 108),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3037,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5568 u56 56) u120 120),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u109 Z2364 109),Z3323,Z4668⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4848 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1565 29),(R (R Z5811 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2589 49),Z3735⟩,⟨⟨(R u65 Z447 65),Z5224,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u45 Z1885 45),(R (R Z7088 u44 44) u108 108),(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2952,(R Z4039 u8 8)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5379 u20 20),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z2156,(R (R (R Z7714 u44 44) u92 92) u108 108),Z2156,Z2156⟩,Z3067,Z4461⟩,⟨⟨(R u24 Z1149 24),(R Z5609 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u109 Z2421 109),Z3378,(R (R Z4716 u56 56) u120 120)⟩⟩,⟨⟨⟨Z186,(R (R Z4876 u8 8) u103 103),Z186,Z186⟩,⟨Z1712,(R (R Z5858 u56 56) u120 120),Z1712,Z1712⟩,Z2662,Z3813⟩,⟨⟨(R u76 Z501 76),(R (R Z5254 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1957,Z7307,Z1957,Z1957⟩,Z2983,Z4196⟩,⟨⟨Z921,(R Z5417 u20 20),Z921,Z921⟩,⟨Z2203,(R Z7767 u64 64),Z2203,Z2203⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),Z4531⟩,⟨⟨Z1317,(R (R Z5676 u56 56) u120 120),Z1317,Z1317⟩,(R Z2482 u108 108),Z3463,(R (R (R Z4764 u8 8) u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4775 u8 8),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1328 u30 30),(R (R Z5703 u56 56) u120 120),(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u49 Z2496 49),Z3491⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4885 u8 8) u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1749,(R (R Z5870 u56 56) u120 120),Z1749,Z1749⟩,Z2674,Z3843⟩,⟨⟨Z525,Z5265,Z525,Z525⟩,⟨Z1967,Z7318,Z1967,Z1967⟩,Z2989,(R Z4224 u103 103)⟩,⟨⟨Z931,Z5443,Z931,Z931⟩,⟨(R Z2211 u44 44),(R (R Z7778 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3234 u64 64),Z4548⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4804 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1408 u89 89) u92 92) u95 95),Z5735,(R (R (R Z1408 u89 89) u92 92) u95 95),(R (R (R Z1408 u89 89) u92 92) u95 95)⟩,(R u113 Z2516 113),Z3582⟩,⟨⟨Z294,(R (R (R Z5084 u20 20) u56 56) u120 120),Z294,Z294⟩,⟨Z1815,(R (R Z6841 u44 44) u108 108),Z1815,Z1815⟩,Z2752,Z3881⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5306,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z2003,(R Z7538 u64 64),Z2003,Z2003⟩,Z3021,(R Z4296 u20 20)⟩,⟨⟨Z985,(R (R Z5528 u56 56) u120 120),Z985,Z985⟩,⟨(R u109 Z2318 109),(R (R Z7819 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3302,(R Z4624 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4835 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u93 Z1531 93) 94),(R (R Z5775 u56 56) u120 120),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u113 Z2552 113),Z3675⟩,⟨⟨(R Z352 u103 103),(R (R Z5187 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1848,(R (R Z6952 u44 44) u108 108),Z1848,Z1848⟩,(R (R Z2834 u103 103) u120 120),(R Z4004 u8 8)⟩,⟨⟨(R u80 Z755 80),(R Z5353 u20 20),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u45 Z2084 45),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3044,(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R u24 Z1096 24),(R (R Z5582 u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u45 Z2384 45),Z3337,Z4688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1606,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1606,Z1606⟩,(R u113 Z2604 113),Z3761⟩,⟨⟨Z476,(R Z5239 u103 103),Z476,Z476⟩,⟨(R u109 Z1917 109),(R (R Z7145 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2965,(R Z4128 u20 20)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5394 u20 20) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2171,(R (R Z7741 u44 44) u108 108),Z2171,Z2171⟩,Z3089,Z4488⟩,⟨⟨Z1193,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1193,Z1193⟩,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3424,Z4729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4781 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1357 u89 89) u92 92),(R (R Z5713 u56 56) u120 120),(R (R Z1357 u89 89) u92 92),(R (R Z1357 u89 89) u92 92)⟩,(R u49 Z2502 49),Z3500⟩,⟨⟨Z247,(R (R (R Z4890 u8 8) u56 56) u120 120),Z247,Z247⟩,⟨Z1756,(R (R Z6003 u44 44) u108 108),Z1756,Z1756⟩,Z2678,Z3855⟩,⟨⟨(R u76 Z539 76),(R (R Z5281 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1973,(R (R (R Z7382 u44 44) u64 64) u108 108),Z1973,Z1973⟩,Z2994,(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z936,Z5457,Z936,Z936⟩,⟨Z2235,(R Z7793 u64 64),Z2235,Z2235⟩,Z3245,Z4564⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4812 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1417,(R (R Z5743 u56 56) u120 120),Z1417,Z1417⟩,Z2522,Z3613⟩,⟨⟨Z300,(R (R Z5123 u56 56) u120 120),Z300,Z300⟩,⟨Z1821,(R (R Z6856 u44 44) u108 108),Z1821,Z1821⟩,Z2770,Z3885⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5322 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z2035,(R (R Z7548 u44 44) u108 108),Z2035,Z2035⟩,Z3029,(R Z4306 u20 20)⟩,⟨⟨Z1019,Z5540,Z1019,Z1019⟩,⟨(R u109 Z2356 109),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3314 u120 120),(R Z4641 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4839 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 (R u93 Z1535 93) 94),(R (R Z5784 u56 56) u120 120),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u113 Z2557 113),Z3703⟩,⟨⟨(R u80 Z390 80),Z5210,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1860,(R (R Z7002 u44 44) u108 108),Z1860,Z1860⟩,(R u49 Z2895 49),(R Z4024 u8 8)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u109 Z2116 109),(R Z7632 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3048,Z4428⟩,⟨⟨(R u24 Z1107 24),(R (R Z5594 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u45 Z2395 45),Z3352,(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4860 u8 8) u103 103),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2614 113),Z3769⟩,⟨⟨(R u76 Z488 76),(R (R Z5243 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1936,Z7206,Z1936,Z1936⟩,Z2970,Z4164⟩,⟨⟨Z883,(R (R (R Z5404 u20 20) u56 56) u120 120),Z883,Z883⟩,⟨(R Z2183 u108 108),(R (R Z7748 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3102 u92 92) u108 108),Z4503⟩,⟨⟨(R (R Z1199 u88 88) u95 95),(R (R Z5647 u56 56) u120 120),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,Z2469,Z3452,(R Z4755 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4789 u8 8) u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1365,Z5718,Z1365,Z1365⟩,(R u113 Z2508 113),Z3506⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4900 u8 8) u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1763,Z6611,Z1763,Z1763⟩,(R u49 Z2693 49),Z3866⟩,⟨⟨(R u76 Z544 76),(R Z5289 u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1980,(R (R (R Z7515 u44 44) u92 92) u108 108),Z1980,Z1980⟩,Z2999,Z4252⟩,⟨⟨(R Z960 u20 20),(R (R Z5477 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z2239 u108 108),(R (R Z7799 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3261 u95 95) u125 125),Z4580⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4826 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5750,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,(R u49 Z2528 49),Z3619⟩,⟨⟨Z329,(R (R Z5144 u56 56) u120 120),Z329,Z329⟩,⟨Z1828,(R (R Z6865 u44 44) u108 108),Z1828,Z1828⟩,(R Z2783 u120 120),(R Z3980 u8 8)⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z5335 u20 20),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z2074,(R (R (R Z7581 u44 44) u92 92) u108 108),Z2074,Z2074⟩,Z3033,Z4328⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5555 u56 56) u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2361 109),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3319,(R (R Z4657 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1555 29),(R Z5794 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2579 49),Z3716⟩,⟨⟨(R Z402 u88 88),(R (R Z5218 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1869 u108 108),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2933 113),(R (R (R Z4034 u8 8) u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z2136,(R (R (R Z7705 u44 44) u92 92) u108 108),Z2136,Z2136⟩,Z3052,(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R u94 Z1139 94),Z5605,(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u109 Z2409 109),Z3372,(R (R Z4711 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4873 u8 8),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5849 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2628,Z3794⟩,⟨⟨(R u76 Z498 76),(R Z5250 u103 103),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1946 u46 46),(R (R Z7265 u44 44) u108 108),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2976,(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5412 u20 20) u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2187,(R (R Z7752 u44 44) u108 108),Z2187,Z2187⟩,(R u45 (R u29 Z3121 29) 45),(R Z4521 u103 103)⟩,⟨⟨Z1278,Z5661,Z1278,Z1278⟩,(R u80 Z2476 80),Z3458,(R Z4759 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4796 u8 8) u20 20),Z35,Z35⟩,⟨Z1376,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1376,Z1376⟩,(R u113 Z2512 113),Z3566⟩,⟨⟨Z283,(R (R Z5069 u56 56) u120 120),Z283,Z283⟩,⟨Z1800,(R (R Z6757 u44 44) u108 108),Z1800,Z1800⟩,(R (R Z2731 u85 85) u125 125),Z3875⟩,⟨⟨(R u76 Z548 76),Z5296,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1990,(R (R Z7532 u44 44) u108 108),Z1990,Z1990⟩,Z3011,(R Z4267 u20 20)⟩,⟨⟨Z970,(R (R Z5499 u56 56) u120 120),Z970,Z970⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7807 u64 64),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3294,(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4830 u8 8) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u29 Z1483 29) u30 30),(R Z5761 u103 103),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u49 Z2532 49),Z3651⟩,⟨⟨(R Z348 u103 103),(R (R (R Z5168 u56 56) u103 103) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1837,(R Z6873 u64 64),Z1837,Z1837⟩,Z2807,(R Z3998 u8 8)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5348 u20 20) u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7604 u64 64),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3038,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R u29 Z1050 29),Z5570,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u109 Z2365 109),Z3325,Z4671⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4849 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1566 29),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2590 49),Z3756⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z5231 u56 56) u120 120),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u45 Z1886 45),(R Z7106 u64 64),(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2953,(R Z4040 u8 8)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5380 u20 20),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R (R Z3078 u44 44) u64 64),Z4464⟩,⟨⟨(R u24 Z1152 24),(R (R Z5613 u56 56) u120 120),(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R u109 Z2424 109),Z3382,(R (R Z4717 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1723,(R (R Z5863 u56 56) u120 120),Z1723,Z1723⟩,Z2663,Z3816⟩,⟨⟨Z505,Z5255,Z505,Z505⟩,⟨Z1961,(R Z7309 u92 92),Z1961,Z1961⟩,Z2984,Z4204⟩,⟨⟨Z922,(R (R Z5427 u56 56) u120 120),Z922,Z922⟩,⟨Z2204,(R (R Z7769 u44 44) u108 108),Z2204,Z2204⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4537 u56 56) u120 120)⟩,⟨⟨Z1321,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1321,Z1321⟩,(R u49 Z2490 49),Z3465,(R Z4765 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19410 ok19410)
