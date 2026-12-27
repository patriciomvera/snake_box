import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s26105 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293529) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 100065759117336) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 112163071557696) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 882782498684698636) (lf 16577798375) (lf 16577798375))) (node (node (lf 4899020805) (lf 10939990040) (lf 4899020805) (lf 4899020805)) (node (lf 11142328842320922066958) (lf 7084369465202851627036) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130305886822541) (lf 1144052852273938510) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 134151425392676) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801187861) (lf 1008906383028650038) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 1134999473396514856) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 16845668388) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345131228) (lf 15838576728) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101715094462601) (lf 1135023662652096579) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 9371909855430677545006) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 7231799291609604079624) (lf 8523604047) (lf 8523604047)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 57728185999369) (lf 10201186328) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035937878814244998) (lf 1008911877164236864) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 140747018862606) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900812294652502148) (lf 85769423708188) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12282388627) (lf 1008892084881047580) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 138553498501216) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 108862791794726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626117) (lf 13087801408) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 9371810775139363586092) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438565912) (lf 16846225512) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2105473) (lf 7305793459875714990136) (lf 2105473) (lf 2105473))) (node (node (lf 120958896808084) (lf 1144037461594194016) (lf 120958896808084) (lf 120958896808084)) (node (lf 9298023808193998979228) (lf 9298023803242437673012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 106994141370981130044981282) (lf 101164197019656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3342711) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 123158724870216) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 90170020102166) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 918841537910636588) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447589) (lf 139648446742556) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 1130533257969762312) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298262528114529304756) (lf 8781541983078813581350) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118207768879251) (lf 112163272900684) (lf 118207768879251) (lf 118207768879251)) (node (lf 864792845495992488) (lf 9298167914032467279916) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056415) (lf 1130512371275055172) (lf 2056415) (lf 2056415)) (node (lf 141304291885248) (lf 1107993268392230980) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 794689) (lf 6641530511643681980440) (lf 794689) (lf 794689)) (node (lf 17114325167) (lf 139650057355316) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 8560172030501967134728) (lf 1876069) (lf 1876069)) (lf 3195205))) (node (node (node (lf 4764852231) (lf 3506559) (lf 4764852231) (lf 4764852231)) (node (lf 95119232770189) (lf 7895981168451274506268) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 9372081008709192351820) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 8560181045397803286550) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1006739465) (lf 13087653934) (lf 1006739465) (lf 1006739465)) (node (lf 34638441930791) (lf 7822320299542938452008) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426915254343) (lf 1130531059751780372) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 108864805060676) (lf 2056315) (lf 2056315))) (node (node (lf 1677910025) (lf 116553870327875) (lf 1677910025) (lf 1677910025)) (node (lf 1564861) (lf 900815590502498350) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 138005219033176) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 9445804952201567518828) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 8264916047727113371672) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1008906378532208694) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 8707529812508821061644) (lf 15906676901) (lf 15906676901)) (lf 3440975)))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 7822284261949826400280) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 1008911876090347584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 9003074034455920082956) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325703) (lf 1143997876692082712) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384971407) (lf 864776895597117468) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879339946054) (lf 138552693194836) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 70926084186217) (lf 7305793448880598712356) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321931657363) (lf 918839882200670272) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 7822203208151649861676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1130511269750145062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 17180917848) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101165338640532) (lf 14362001475) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107757) (lf 11677859886) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 6125057697579801018376) (lf 17114587351) (lf 17114587351)) (lf 3375405))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 116558433779736) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 12885819456) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474212521) (lf 90169885884436) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624254603) (lf 1134992876326379548) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 7896161312436369653788) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 17046683760) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 130853024677926) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822122132367603810436) (lf 1144019869408149568) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11511025036863824265240) (lf 8265060173910305767468) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778333) (lf 16509747227) (lf 778333) (lf 778333)) (node (lf 70927023743073) (lf 8707755016679445807160) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 12751913102) (lf 1597552) (lf 12751913102) (lf 12751913102)) (node (lf 8523358271) (lf 9371864822732938641460) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163)) (lf 3211577))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 6715371533333206204444) (lf 15772000427) (lf 15772000427)) (node (lf 15638012101) (lf 139651399532616) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930637) (lf 7305658333195195957270) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 94568939651116) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996881045) (lf 9297933724652820332584) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 1153059502443986952) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798700558169410289718) (lf 1107976775717814310) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100615582834823) (lf 1008918479804039244) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845361676440) (lf 139649520484396) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1126021967398977738) (lf 1130534361507938372) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304157438144) (lf 1071965570348023878) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1351843) (lf 702645112269930520) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 7896071254737473241142) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258149) (lf 891787498916200456) (lf 7047258149) (lf 7047258149)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 819738699561877528) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 7084333436405832597532) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980293) (lf 1008923970718318670) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574823) (lf 91270471270436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 149534520999944) (lf 918841538447507508) (lf 149534520999944) (lf 149534520999944)) (node (lf 34638307581975) (lf 7822338313941447966760) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 10066550806) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089211) (lf 130855037943876) (lf 2089211) (lf 2089211))) (node (node (lf 1677893641) (lf 123158389325902) (lf 1677893641) (lf 1677893641)) (node (lf 1564851) (lf 9298077843139431333934) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 1130534364192292972) (lf 14832804045) (lf 14832804045)) (lf 3277077)) (node (node (lf 8412490009117514285188) (lf 9371720692151699734552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 117659958689846) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 101164465455116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 105563317338136) (lf 31338833174565) (lf 31338833174565)) (node (lf 98530627489893313900199942) (lf 7896161332227578953792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 7305658328797149446158) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370117) (lf 900805692213452828) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071952929991475342) (lf 105563585773596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879339913230) (lf 123159664394326) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 1044925280483475492) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670547) (lf 954868679756505152) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1130533259983028262) (lf 53332287348809) (lf 53332287348809)) (node (lf 115457138711704186097745982) (lf 130857722298476) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 237595) (lf 123156241973344) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 9372080992216517935150) (lf 12953559197) (lf 12953559197)) (node (lf 6510338137) (lf 738665111585325064) (lf 6510338137) (lf 6510338137)) (lf 3457327))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 1008889886931681304) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964745) (lf 139650862661696) (lf 48933166964745) (lf 48933166964745)) (node (lf 1049465172316979368) (lf 108861583835156) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 900827139132686376) (lf 1155085) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 117658213859356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 51133264076869) (lf 1130484879457419272) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104664461525) (lf 7231952430489609371686) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822230220957885309060) (lf 109964249645128) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719529) (lf 8265096202707324796972) (lf 106115288719529) (lf 106115288719529)) (node (lf 680011) (lf 1130511270958104632) (lf 680011) (lf 680011)) (node (lf 70926889525313) (lf 9445840952411284226104) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 122058542596238) (lf 16912449603) (lf 122058542596238) (lf 122058542596238)) (node (lf 12953575607) (lf 116560312827956) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 135249057988616) (lf 1892547) (lf 1892547)) (lf 3506491))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 8264898035527627112476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 9371900864724097204300) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016382146554406048989228) (lf 108861718052886) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828892453707914) (lf 1135001675037114412) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 6936804533563976614036) (lf 7379517376979811090472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 1130494775867523092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323383) (lf 107764488110136) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14429642899) (lf 13691543628) (lf 14429642899) (lf 14429642899)) (node (lf 1007677) (lf 7896026214343152943150) (lf 1007677) (lf 1007677)) (node (lf 8389402717) (lf 1130531063107223622) (lf 8389402717) (lf 8389402717)) (node (lf 3482023) (lf 8781695123058330501190) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 7822176175558769311768) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 900819986267308086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1044909887320686600) (lf 7852564517) (lf 7852564517)) (lf 3342663))) (node (node (node (lf 10134610055) (lf 918841536568459288) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674252) (lf 9371729701549977747484) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871693) (lf 123152819290190) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856700463) (lf 8707610890496253411364) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161191059) (lf 1008905283517022260) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 8265096200508301541416) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 1130511268676403222) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 70926889558125) (lf 13288276038) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48929945329673) (lf 138546787237955) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056371) (lf 11677581358) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 1153059509825962102) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 30239724216359) (lf 8264925054926368129048) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 9298167919530025418806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 127552744914956) (lf 7047274567) (lf 7047274567)) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 112160387203096) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 963875880890449984) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129453998121) (lf 108861181181966) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900803497552822404) (lf 107212853329948) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3691421747) (lf 7896125283639350624284) (lf 3691421747) (lf 3691421747)) (node (lf 1835212) (lf 139652339056726) (lf 1835212) (lf 1835212)) (node (lf 16443662515) (lf 9076843009546522525732) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525703317) (lf 105564055928896) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558569) (lf 100067101294636) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332377) (lf 16845832248) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099734106302) (lf 140753461313646) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103914386137229) (lf 15033983072) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091061) (lf 864790089736650804) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 747672310840082440) (lf 17248821469) (lf 17248821469)) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468516) (lf 10201464856) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259970569) (lf 13422411848) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 134150351650836) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 13087604776) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740181) (lf 10469900316) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 1130511267736879112) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 9002893904764476096550) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256777044238889312274) (lf 13423370312) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 106115288703129) (lf 963864885774172204) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 1130533261190987832) (lf 1810635) (lf 1810635)) (node (lf 141304359002305) (lf 9002902928456405270596) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 794653) (lf 17047249022) (lf 794653) (lf 794653)) (node (lf 12819292335) (lf 9298167918430513791028) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 828737104132898824) (lf 1925283) (lf 1925283)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 6641602571436743295004) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772246155) (lf 9298167931624653324364) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 140747555733526) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301985295) (lf 954858784151855150) (lf 5301985295) (lf 5301985295)) (node (lf 9002857884217955877012) (lf 8265006128515753967656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 1130504671472320532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1144050111280234678) (lf 129754720993336) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7896026202252887867526) (lf 1135019264605519939) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417819) (lf 105564793733166) (lf 417819) (lf 417819)) (node (lf 6241820701) (lf 138004279394392) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 1062977062656868440) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044026257412) (lf 6420241640352802766872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441906360) (lf 8265060179407863906358) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241477) (lf 8707908112678497615880) (lf 15638241477) (lf 15638241477)) (lf 3457357))) (node (node (node (lf 13355901063) (lf 963853888912908312) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 810733702350274588) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738445) (lf 917582) (lf 14832738445) (lf 14832738445)) (node (lf 139654017663206) (lf 11006574628) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 945853788350218387) (lf 900819985864613942) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802102669479) (lf 1008898683024703528) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1130537656955863062) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852565098911132447113276) (lf 134153707094086) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5973155865) (lf 1008922871206674499) (lf 5973155865) (lf 5973155865)) (node (lf 4362575925) (lf 9298113871936450363438) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 81372987424776) (lf 6510338127) (lf 6510338127)) (lf 3195173)) (node (node (lf 88859811120682653817520134) (lf 810731501045317656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 139650191573046) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 135249326424076) (lf 7986798663) (lf 7986798663)) (lf 3473751))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 9297978751853001097240) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 9298077853035035983936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 8707745985290935238668) (lf 15638257863) (lf 15638257863))) (node (node (lf 2751668233) (lf 10201096216) (lf 2751668233) (lf 2751668233)) (node (lf 11142328850567594852366) (lf 7527091322972686172188) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 117661971955796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 135250937036836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840616371656237074) (lf 12214362166) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135801968320663) (lf 138549740404776) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1130533259848810532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345131196) (lf 15972810840) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101715094446217) (lf 1144030862041055299) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074909) (lf 1008901981559586862) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 675614716802023432) (lf 15101321431) (lf 15101321431)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3260777) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 1134990677303214104) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 123158187999296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960348811304) (lf 7305739393590442262542) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1138699) (lf 10940022812) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 85769423798300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 139653010145376) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 11140792358) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 1135012670153392192) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638497305) (lf 109962706092076) (lf 31339638497305) (lf 31339638497305)) (node (lf 12691760790363645214744) (lf 16846258284) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 70927023841393) (lf 882806687940509752) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 120958896808076) (lf 1144037459110920259) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564735) (lf 9371810779537410097204) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 107761266884616) (lf 1892581) (lf 1892581)) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 9372080980121890029592) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 13422690376) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023324234301610) (lf 7305649325995941199894) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 954857684640227372) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 7527046293573482151976) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 1130534357481406472) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041811574325428) (lf 9002902911963730853926) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10268893319) (lf 954875276826345539) (lf 10268893319) (lf 10268893319)) (node (lf 864792845495992472) (lf 9371954890327439704108) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 138001863344196) (lf 1728715) (lf 1728715)) (node (lf 1157564759124213952) (lf 8707908145663846449220) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1297089473536032792) (lf 7084252369413516525592) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 2089151) (lf 9372080995515052818484) (lf 2089151) (lf 2089151)) (node (lf 7315726437) (lf 8707745983091911983112) (lf 7315726437) (lf 7315726437)) (lf 3260741))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125925) (lf 8264916049926136627228) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601153092) (lf 1008922871206674510) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135037413930401964) (lf 1062931982679998486) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 122893) (lf 1135014320159031342) (lf 122893) (lf 122893)) (node (lf 31339772698647) (lf 109962437656616) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1130533258775068692) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 13154058308) (lf 1024123) (lf 1024123))) (node (node (lf 5972893719) (lf 117653516173379) (lf 5972893719) (lf 5972893719)) (node (lf 1548467) (lf 109962840309806) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 140754333728856) (lf 15101305037) (lf 15101305037)) (lf 3260685)) (node (node (lf 125906229436549) (lf 774702706307989528) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 12214452278) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 90169349013516) (lf 16443547845) (lf 16443547845)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 7896071238244798824472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 105560633098304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 9445795892225754628108) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370119) (lf 819740898585133084) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 7822284264148849655836) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423038629232654) (lf 139652204838996) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200723052) (lf 882795692824231972) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 99516071190675) (lf 918841539252813888) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 8264925065921484406828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1130512369261789222) (lf 53332287348821) (lf 53332287348821)) (node (lf 115457138711704186634747998) (lf 129757942218856) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 828746454143238280) (lf 14362894422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107741) (lf 1135002771931398190) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 90169080578056) (lf 1827031) (lf 1827031)) (lf 3391789))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 9298113859841822457880) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 1135012667536048192) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 91269397528596) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476787339) (lf 1135014318951071772) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 954848890426392604) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1144052852273938544) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 134151559610406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230220957885309074) (lf 1144019866924638272) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11511056563710483300376) (lf 112161729380396) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761931) (lf 16509788278) (lf 761931) (lf 761931)) (node (lf 70927023743041) (lf 8781541992974418231352) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 14899396750) (lf 138549404860528) (lf 14899396750) (lf 14899396750)) (node (lf 4228309039) (lf 1008905279020580916) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131)) (lf 3277113))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 7084306414808068325404) (lf 11745452171) (lf 11745452171)) (node (lf 13490495625) (lf 954875276826361932) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 8560036930209727168534) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907278172292) (lf 107213927350316) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702859460773) (lf 7379508369780556333096) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330671253) (lf 16845471756) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421719) (lf 8707908129171172032550) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118207768879239) (lf 112161125695564) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 9372080991117006307372) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1130537660042870852) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 1098987168514900038) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 85772107743256) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 8265006136212335362102) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 8560181037701221892104) (lf 7315693637) (lf 7315693637)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 864774695835664408) (lf 10134560903) (lf 10134560903)) (node (lf 846771849111306380) (lf 783712102304301084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980237) (lf 117655261069390) (lf 13758980237) (lf 13758980237)) (node (lf 62129856897103) (lf 7231871364596804927524) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1543675923) (lf 98961281540148) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 9298077839840896450600) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 10067337238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056435) (lf 134153572876356) (lf 2056435) (lf 2056435))) (node (node (lf 3825410069) (lf 7516831811) (lf 3825410069) (lf 3825410069)) (node (lf 1564843) (lf 954858784151945262) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1099008059235991579) (lf 16980353237) (lf 16980353237)) (lf 3162391)) (node (node (lf 8412526037914533249156) (lf 7084333434206809341976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 9371909859828724056118) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 9371810764144247308312) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217785703672605851654) (lf 116561118134336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 9445480641351349747726) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261111941) (lf 918820090991370268) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176664260750) (lf 9371810766343270563868) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644899552838074382) (lf 14362214486) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986913395) (lf 1062939679261392932) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 1008911880586788928) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 9371756731943835041836) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 1130534359494672422) (lf 53332287348761) (lf 53332287348761)) (node (lf 115457101795695841518534718) (lf 135255768875116) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1286173) (lf 123158389456992) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 8264961099116549947444) (lf 16980123837) (lf 16980123837)) (node (lf 8657838169) (lf 8707601867903835865096) (lf 8657838169) (lf 8657838169)) (lf 3522863))) (node (node (node (lf 2483134469) (lf 3506545) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 123155503644696) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 9372081002112122585152) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541313192) (lf 9932832788) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3020136461) (lf 918841537642201128) (lf 3020136461) (lf 3020136461)) (node (lf 93091568025198314593337380) (lf 1008892085954936860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 1130494775062216712) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461493) (lf 7305739406784581795878) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 963880277192015939) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 116559775957036) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 1130512370469748792) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889394241) (lf 891820484265033796) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 237593) (lf 16913031292) (lf 237593) (lf 237593)) (node (lf 12953575599) (lf 117659824472116) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 140746616209416) (lf 1892515) (lf 1892515)) (lf 3522875))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 756690506821730332) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 963882477960216652) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 10067050518) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7527046286980775231620) (lf 1135001672419401772) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759972) (lf 819747498674798632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 9932333076) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 108863999754296) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282159239) (lf 13690830915) (lf 12282159239) (lf 12282159239)) (node (lf 516139) (lf 8264961095818015064110) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 1130533262130511942) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 9003056051943247773766) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044227608610) (lf 7895963151853741735960) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151800) (lf 109963377180726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1062924286098604040) (lf 6778560549) (lf 6778560549)) (lf 3375437))) (node (node (node (lf 11208351879) (lf 83568118751256) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 7084360458003596869660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832738501) (lf 15033172046) (lf 14832738501) (lf 14832738501)) (node (lf 69826438094895) (lf 101166076067876) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013723795) (lf 1008905279020490804) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 116559507521576) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038389123694614) (lf 1130512368188047382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672658419772) (lf 127556637229126) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48932092846101) (lf 138551552344142) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056363) (lf 1135002771931119662) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 76974940848136) (lf 16980353181) (lf 16980353181)) (lf 3522845)) (node (node (lf 88858040197222780681601030) (lf 95667712540696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 9371954895824997842998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 129751768203276) (lf 7047274535) (lf 7047274535)) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 963853888912998424) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 117660629778496) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 9530179598) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900812293645844612) (lf 963856087936163868) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12282405043) (lf 918820093407363100) (lf 12282405043) (lf 12282405043)) (node (lf 1835208) (lf 15033303136) (lf 1835208) (lf 1835208)) (node (lf 16577880275) (lf 9003074047650059616292) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 105560633008192) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 7822284272944942678060) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287234073) (lf 16845930564) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445881521099733975230) (lf 135256305746036) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 121506572181645) (lf 1135030262339436640) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 8265006135112823734324) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 8707610875103090622472) (lf 140752589668572) (lf 140752589668572)) (lf 3473717))) (node (node (node (lf 4630814725) (lf 3211639) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 1134990677303492632) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 1144024264971239496) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 135249863294996) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017453136196747268) (lf 864785697394393132) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 99517816152213) (lf 1134992876326748188) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 1130512367248523272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980596) (lf 9445615762534310641702) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84023517546404981246148614) (lf 1135017070347386952) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973658265) (lf 117659287601196) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056413) (lf 1130534360702631992) (lf 2056413) (lf 2056413)) (node (lf 141304358772929) (lf 9445624786226239815748) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6510092317) (lf 1144052856904466556) (lf 6510092317) (lf 6510092317)) (node (lf 1564855) (lf 9371954894725486215220) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 8560117987306438590472) (lf 1990851) (lf 1990851)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 11068532857727317475340) (lf 7084324429206577840156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1053954476615417994) (lf 13691125836) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 7305739397988488773654) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222795) (lf 963865983540813870) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 864783494948585512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 882786895388696596) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 134152767569976) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1253401) (lf 1135019269370642508) (lf 1253401) (lf 1253401)) (node (lf 352283) (lf 9298023799943902789678) (lf 352283) (lf 352283)) (node (lf 8389369933) (lf 138004547862616) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 1108016358136594520) (lf 3211529) (lf 3211529))) (node (node (lf 99517413531813) (lf 6641602569237720039448) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 112162400469046) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 9076842994153359736840) (lf 15638241445) (lf 15638241445)) (lf 3490125))) (node (node (node (lf 13356032135) (lf 1008895936929988632) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 98966515908636) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480269) (lf 138546787516494) (lf 15906480269) (lf 15906480269)) (node (lf 131407344877742) (lf 127554355527716) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 918834384642531382) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 123156577386536) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 1130538756467507222) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719085) (lf 135253218738246) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48932092846089) (lf 116555749425219) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 9371900848231422787630) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 8707529810309797806088) (lf 8523620447) (lf 8523620447)) (lf 3260709)) (node (node (lf 88859811120685952352403462) (lf 98966247473176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 109964048269376) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798631) (lf 140746884644876) (lf 7986798631) (lf 7986798631)) (lf 3178841))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 6715398561535624495238) (lf 7527136356769936703512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7822338331541218279556) (lf 9371864829330008408128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 891789697939456012) (lf 15638257831) (lf 15638257831))) (node (node (lf 4899151881) (lf 13087473688) (lf 4899151881) (lf 4899151881)) (node (lf 11142328850567594819598) (lf 100066027552796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028197556295) (lf 123159530176596) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926084202605) (lf 140748495257636) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 83418980840614172431630340) (lf 13087719478) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 139649252048936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 16845684774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345000124) (lf 16375513176) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828746454143238280) (lf 1008923970718318659) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107765) (lf 123156980039726) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 8559964864919107715080) (lf 17114603743) (lf 17114603743)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 1143997876692172824) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575395639430) (lf 9298167925027583557696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960214593576) (lf 1062927584633487374) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9597722763) (lf 10469531676) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 10469621788) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 9372081019704308629600) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 127554489745446) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136348821) (lf 1135012667535679552) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953443865) (lf 7822338316140471222316) (lf 35737953443865) (lf 35737953443865)) (node (lf 12691792317210438467608) (lf 16846274670) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 70927023841377) (lf 891813887195267128) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 990895282651824268) (lf 1335408) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362592311) (lf 109963242962996) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 108860778528776) (lf 1925349) (lf 1925349)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 6346436651858344083484) (lf 11745468587) (lf 11745468587)) (node (lf 13490512009) (lf 1144024264971518024) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 8560027923010472411158) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 963864884029186092) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025317) (lf 7822194198753371848744) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 1130537656016338952) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 1044926379995103270) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 963882476215304259) (lf 12282175639) (lf 12282175639)) (node (lf 833265998702641304) (lf 11543642156) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056403) (lf 1130531062973005892) (lf 2056403) (lf 2056403)) (node (lf 1157564759124213952) (lf 1044943972181147718) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 303139) (lf 702645109988229144) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (lf 3293509))) (node (node (node (lf 4764917767) (lf 774702703288090648) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125901) (lf 774704905331245084) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249052438445024641036) (lf 14227767374) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135037413527748780) (lf 9076870023447705403414) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 122889) (lf 864790088998453300) (lf 122889) (lf 122889)) (node (lf 65424767508519) (lf 9298059825442386935848) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 1130537656821645332) (lf 65426915254295) (lf 65426915254295)) (node (lf 1040507) (lf 127556503011396) (lf 1040507) (lf 1040507))) (node (node (lf 48929945346057) (lf 123156241842254) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548459) (lf 9371846805035894243374) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1130537662458789992) (lf 16980386013) (lf 16980386013)) (lf 3457297)) (node (node (lf 6641602578041397330052) (lf 94568200896536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 116560447045686) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 91268860657676) (lf 16443547813) (lf 16443547813)) (lf 3490127)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 8265006119719660945432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 12885540928) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 9445804899425009385484) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261111943) (lf 864776894858919964) (lf 110512261111943) (lf 110512261111943)) (node (lf 855780147877691534) (lf 8265006121918684200988) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920480632667160590) (lf 9372081013107238862932) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1657395039200723048) (lf 891802892078989348) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 117108257235091) (lf 105558351306816) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 7084360466799689891884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 137999850078246) (lf 48934106603593) (lf 48934106603593)) (node (lf 115457138711704186634747966) (lf 130857453863016) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 101165338640520) (lf 1135024762163740739) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953559221) (lf 138550143057966) (lf 12953559221) (lf 12953559221)) (node (lf 2089183) (lf 7231862342004387381256) (lf 2089183) (lf 2089183)) (lf 3457325))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 117657945423896) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 1144019866925006912) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542568) (lf 101165002326036) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624270987) (lf 1144000075715338268) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 116558702215196) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 139654889193596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 135251071254566) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230218758660702340) (lf 1144021520621748288) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719541) (lf 954857684640317484) (lf 106115288719541) (lf 106115288719541)) (node (lf 761883) (lf 16846340214) (lf 761883) (lf 761883)) (node (lf 70927023611969) (lf 9002902921859335503928) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14899724438) (lf 139648916504688) (lf 14899724438) (lf 14899724438)) (node (lf 8523341879) (lf 12080234548) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 130851011411976) (lf 1925351) (lf 1925351)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 7527028272577902870556) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 116561923440716) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 101165136543766) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918820095354028164) (lf 11544059948) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702859460757) (lf 7822230227550390878248) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 1130531059214909452) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421687) (lf 8781695105466144456742) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782161559) (lf 112157702848579) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 8264952088618760306734) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 1130538759554515012) (lf 6510321749) (lf 6510321749)) (node (lf 3416479) (lf 1107994367903858758) (lf 3416479) (lf 3416479))) (node (node (lf 1400995) (lf 9297861658262689251352) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 105565330604086) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 8707754990291166740488) (lf 7315693605) (lf 7315693605)) (lf 3260743))) (node (node (node (lf 11208302727) (lf 900803493190197272) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674276) (lf 783712104586002460) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 14362001486) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574799) (lf 7305658340891777351716) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10134659219) (lf 107214463942708) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 1008898681950814248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 16845553686) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056427) (lf 135253084520516) (lf 2056427) (lf 2056427))) (node (node (lf 5972893717) (lf 1335374) (lf 5972893717) (lf 5972893717)) (node (lf 2056383) (lf 963865983540903982) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1130537662727225452) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 8412526040113556504708) (lf 783709903281045528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 1008906379606097974) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 108861046964236) (lf 7449944167) (lf 7449944167)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 109961363914776) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 9298113881832055013440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 101164599672846) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 918841536836894748) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 109961632350236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101173961) (lf 1144031961552912470) (lf 15101173961) (lf 15101173961)) (node (lf 16577896691) (lf 1107975676206186532) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 1008911876090257472) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813353) (lf 7084369473998944649260) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106505241) (lf 1130538757541249062) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304358953199) (lf 140753327095916) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1946329101) (lf 15033720928) (lf 1946329101) (lf 1946329101)) (node (lf 12685058221) (lf 100067638165556) (lf 12685058221) (lf 12685058221)) (node (lf 12987084341976450695256) (lf 91268592222216) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160329) (lf 9298167903037351002136) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 112163608428616) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108407095464) (lf 127553281785876) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 5167620109) (lf 107213658636328) (lf 5167620109) (lf 5167620109)) (node (lf 93091568025198314593337364) (lf 123155772080156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 16845438984) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664330421) (lf 7305793449980110340134) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 13423108168) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107875993) (lf 9371900847131911159852) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827037) (lf 138001058037816) (lf 1827037) (lf 1827037)) (node (lf 70926084087873) (lf 8560181070686570725444) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 6509797401) (lf 17046986878) (lf 6509797401) (lf 6509797401)) (node (lf 1581247) (lf 1008905280094470196) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 7231952413996934955016) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 92369446043676) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 117661435084876) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 130851950936086) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828892453707908) (lf 1144008871808360492) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424759956) (lf 100066832859176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 9933119508) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1144050111280365782) (lf 12348751928) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14429642887) (lf 13691805772) (lf 14429642887) (lf 14429642887)) (node (lf 516123) (lf 100067235512366) (lf 516123) (lf 516123)) (node (lf 6241820749) (lf 1130537660177088582) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 9076870049835984470086) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 8264898033328603856920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922748) (lf 9371846809433940754486) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 1098953083654438920) (lf 15906709733) (lf 15906709733)) (lf 3391821))) (node (node (node (lf 13355835527) (lf 107212584894488) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763625100) (lf 810733700068573212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480325) (lf 1135030259721961550) (lf 15906480325) (lf 15906480325)) (node (lf 140203773485231) (lf 107763145932836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 12080144436) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 8265105207707556298792) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 137998776336406) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 129755660517446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3825410057) (lf 139646433083459) (lf 3825410057) (lf 3825410057)) (node (lf 1126004373065187498) (lf 8265096203806836424750) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1826911) (lf 78074452492296) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 88859811120685952419553314) (lf 9371729699350954491928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943859833552900) (lf 12214730806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 130851279847436) (lf 7449927751) (lf 7449927751)) (lf 3408215)))) (node (node (node (node (lf 1335435) (lf 3195235) (lf 1335435) (lf 1335435)) (node (lf 57728185999397) (lf 1008889885857792024) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575462789314) (lf 9298122889031309770816) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282160193960349040680) (lf 130851414065166) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7379454317793297612932) (lf 1008895937198424092) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12148170899) (lf 112160655638556) (lf 12148170899) (lf 12148170899)) (node (lf 15034056904) (lf 1135030259722092640) (lf 15034056904) (lf 15034056904)) (node (lf 16577880243) (lf 101166210285606) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235077) (lf 12886237248) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772715033) (lf 8265006130714777223212) (lf 31339772715033) (lf 31339772715033)) (node (lf 12691792317210438565960) (lf 16845946950) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445881521099197104318) (lf 140753863966836) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 103364630315148) (lf 1135030259721961539) (lf 103364630315148) (lf 103364630315148)) (node (lf 16980091053) (lf 864790092018352180) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 9002758780282980319240) (lf 843877) (lf 843877)) (lf 3506485))) (node (node (node (lf 9463472261) (lf 3277175) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468488) (lf 1143997876692451352) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13490512069) (lf 116561655005256) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 891794095985967124) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049483) (lf 864785690951942188) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573477) (lf 1144000075715706908) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762089264516544363790356) (lf 137997836812296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513849524) (lf 891803991590617126) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10256777044238889312262) (lf 1144024264971190339) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 106115288604825) (lf 1008900882047959084) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827027) (lf 1130538758749208632) (lf 1827027) (lf 1827027)) (node (lf 141304224555201) (lf 1062957271447437380) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 532505) (lf 6346382606463792283672) (lf 532505) (lf 532505)) (node (lf 17114325175) (lf 12080513076) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 7305793433487435923464) (lf 1990819) (lf 1990819)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856059404) (lf 7527046286976412385308) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 138552156323916) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 882787996242837526) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222791) (lf 1008901984982138926) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 105564391079976) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 1130511268542185492) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144050110474928310) (lf 135252279214136) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 13745439023113) (lf 1144026463994478659) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007659) (lf 9371810776238875213870) (lf 1007659) (lf 1007659)) (node (lf 6241755165) (lf 138004682096728) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 1108019656671527000) (lf 3260681) (lf 3260681))) (node (node (lf 95119098552453) (lf 7084324427007554584600) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 954863182198456374) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9003074032256896827400) (lf 16443613413) (lf 16443613413)) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 1008889885857701912) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142112669538808283150) (lf 9297969746852769595420) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306960629957) (lf 16912449614) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017663150) (lf 129753378816036) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46731190542357) (lf 918841538581725238) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 9298167911833444024360) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 11006148635) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 140750776959046) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 84122774184073) (lf 14227767363) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 963865985285799982) (lf 4362575901) (lf 4362575901)) (node (lf 6376054863) (lf 6124994647185017716744) (lf 6376054863) (lf 6376054863)) (lf 3309861)) (node (node (lf 100617059377319) (lf 9371756720948718764056) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 9371846814931498893376) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 7305739392490930634764) (lf 6912794663) (lf 6912794663)) (lf 3211609))))) (node (node (node (node (node (lf 548871) (lf 3391835) (lf 548871) (lf 548871)) (node (lf 8486322024707362447522) (lf 864774696573861912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412634141899923931268) (lf 954868679756595264) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 1062926485121859596) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605869319544422404) (lf 1134990677303123992) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218744414351) (lf 7379562406379015110684) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 14227996756) (lf 61028197523471) (lf 61028197523471)) (node (lf 70926084202601) (lf 7305739405685070168100) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 83418980840616371656237060) (lf 900825483422752832) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651925158) (lf 9372080988917983051816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 1130504672680280102) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445872513899808129212) (lf 16509747288) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84122707067016) (lf 1008923977362178134) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094009373) (lf 9371954891426951331886) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 8707538817509052563464) (lf 1843423) (lf 1843423)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 8265096191712208519192) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 9371954901322555981888) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 1107963581578280974) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476770955) (lf 13087506460) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 1144000075715428380) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916691) (lf 16912449648) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101522781798484) (lf 129753513033766) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6641530511650192507012) (lf 1135014321366990912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11511056563710617616408) (lf 7896125292435443646508) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12691792317210304249880) (lf 16846323828) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 70927023841345) (lf 8560181064089500958776) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12819030159) (lf 917571) (lf 12819030159) (lf 12819030159)) (node (lf 4362592303) (lf 112162266251316) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 9127526408) (lf 1990885) (lf 1990885)) (lf 3178809))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 6420223628153316507676) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 138551887888456) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 91269531746326) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835717) (lf 1008913530458210348) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 774711502401011752) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319253) (lf 1130538755527983112) (lf 134704470319253) (lf 134704470319253)) (node (lf 69826975031351) (lf 1062940778773020710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429659287) (lf 1008918473160097859) (lf 14429659287) (lf 14429659287)) (node (lf 864792845495894168) (lf 138550008840236) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056395) (lf 1130533261996294212) (lf 2056395) (lf 2056395)) (node (lf 141304291655872) (lf 1062958370959065158) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 319523) (lf 8264843990133075312664) (lf 319523) (lf 319523)) (node (lf 8657575993) (lf 7822284278442500816950) (lf 8657575993) (lf 8657575993)) (node (lf 7047258181) (lf 9076680864566774104072) (lf 7047258181) (lf 7047258181)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 783709902542848024) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 94568469331996) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285601153036) (lf 1135023662652096590) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 9076897045045469675542) (lf 1957999) (lf 1957999))) (node (node (lf 106505) (lf 918833285130903604) (lf 106505) (lf 106505)) (node (lf 65424767508503) (lf 9371846801737359360040) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 1130494776001740822) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072827) (lf 129755526299716) (lf 2072827) (lf 2072827))) (node (node (lf 48932092846103) (lf 123151745400899) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056381) (lf 7822338317239982850094) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 1130538761970434152) (lf 15101304989) (lf 15101304989)) (lf 3195157)) (node (node (lf 8412526040113757855906) (lf 9297933715856727310360) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 963870383332311094) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 7305658327697637818380) (lf 15369543845) (lf 15369543845)) (lf 3539279)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 864774698855563288) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 1144019866924728384) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 90169483231246) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001325701) (lf 878307490923020316) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176664260774) (lf 864776897878818844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879339945998) (lf 1008923971792142422) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 8560181053094384680996) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 99516339626131) (lf 107215269249088) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 8264952087519248678956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 1130531060959739942) (lf 48934106603545) (lf 48934106603545)) (node (lf 115457138711704186634616894) (lf 140753058660456) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101165338624136) (lf 1144031961552699459) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953559213) (lf 139649654702126) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 7305649318299359805448) (lf 1843297) (lf 1843297)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 9371909843336049639448) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745223) (lf 138551351017536) (lf 57730333745223) (lf 57730333745223)) (node (lf 1049465172316979368) (lf 107762072190996) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 909820592747806859) (lf 1144021518205829148) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64324987297813) (lf 9298113862040845713436) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 137998641618964) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 140748629475366) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7822230220957683957892) (lf 918844288233209928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107974297) (lf 1008900880974069804) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 17181925504) (lf 778315) (lf 778315)) (node (lf 70926889525345) (lf 1107986671322464312) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 14899724430) (lf 16912769148) (lf 14899724430) (lf 14899724430)) (node (lf 8523341871) (lf 1144013269854961716) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 134149546344456) (lf 1990887) (lf 1990887)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 15771984011) (lf 756690504540028956) (lf 15771984011) (lf 15771984011)) (node (lf 15638012041) (lf 9298113888429124780108) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 107762206408726) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 11543273516) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 98967321215016) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 16845488142) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323415) (lf 9076843010646034153510) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12282159251) (lf 112163273179212) (lf 12282159251) (lf 12282159251)) (node (lf 499739) (lf 98967723868206) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 138001997561926) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 8707908146763358076998) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 9371648634557661675544) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 9298023804341949300790) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 9002902895471056437256) (lf 7852564549) (lf 7852564549)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 918817891968114712) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 95667980976156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 1144031961552699470) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 747687704002871332) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 963869282075697204) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 7896161319033439420456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1130504671606538262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 140750642741316) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 639043) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 1008901980485697582) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1108019656671526939) (lf 16980353229) (lf 16980353229)) (lf 3326231)) (node (node (lf 1368103) (lf 7895990173451506008088) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 123157516910646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 9395961868) (lf 7986815079) (lf 7986815079)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 7896125281440327368728) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821735768159698950) (lf 9371900858127027437632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139051561) (lf 107761669537806) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 756688309476966532) (lf 85767142006812) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8781505959233624260750) (lf 9371846795140289593372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1671368) (lf 138552827412566) (lf 1671368) (lf 1671368)) (node (lf 16443662547) (lf 8707908128071660404772) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 1008913531800387648) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813337) (lf 8264961094718503436332) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 1153059504457252902) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099734106334) (lf 135255903092846) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85837127663780156267462668) (lf 15033172035) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 7527136372163099492404) (lf 12685058205) (lf 12685058205)) (node (lf 17248821471) (lf 6789149491433807593480) (lf 17248821471) (lf 17248821471)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 9371954879332323426328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166948361) (lf 109958679609416) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 130851816718356) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167751181) (lf 11275624488) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740197) (lf 9298167905236374257692) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 1130504670667014152) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705544077493) (lf 8707745999584586399782) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777027746147745798) (lf 13422362691) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106115288703145) (lf 8265105209906579554348) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810643) (lf 1130531062167699512) (lf 1810643) (lf 1810643)) (node (lf 141304359002337) (lf 8707755023276515573828) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 532509) (lf 17046683715) (lf 532509) (lf 532509)) (node (lf 17114341567) (lf 123157382692916) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 7305739390291907379208) (lf 1925315) (lf 1925315)) (lf 3375425))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 9371702679952213475356) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1008918474234003532) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 135249997512726) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171471) (lf 1144021519279570988) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 864783492666884136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 16845537300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050111280365750) (lf 127555697705016) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14429905047) (lf 1135019267223158860) (lf 14429905047) (lf 14429905047)) (node (lf 417835) (lf 7822284274044454305838) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 1130538759688732742) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 9076897071433748742214) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 92369177608216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922744) (lf 7822338321638029361206) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443580645) (lf 1107960283043397640) (lf 16443580645) (lf 16443580645)) (lf 3440973))) (node (node (node (lf 11208417415) (lf 954846689523949592) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 8264952078723155656732) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 1144037459110920270) (lf 13758931085) (lf 13758931085)) (node (lf 140203773452463) (lf 108862657576996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161436819) (lf 1144013269854871604) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 117659019165736) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1130531059885998102) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 130855172161606) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5972893705) (lf 139651063988302) (lf 5972893705) (lf 5972893705)) (node (lf 1548349) (lf 116559910174766) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 5534689829625983565832) (lf 6510338135) (lf 6510338135)) (lf 3178789)) (node (node (lf 88859811084653856798556166) (lf 7084360455804573614104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 138550679928886) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 134149814779916) (lf 7449927719) (lf 7449927719)) (lf 3424599)))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 83570400542744) (lf 57727112224777) (lf 57727112224777)) (node (lf 963880284776317062) (lf 9371909865326282195008) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807456308923179341512744) (lf 135249460641806) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900812294652502150) (lf 1008913529384468508) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16308936883) (lf 9298077833243826683932) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1144037459111051360) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 107763280150566) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136316053) (lf 12885450816) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542185) (lf 105564659515436) (lf 35737953542185) (lf 35737953542185)) (node (lf 103971162662587912732344344) (lf 2056280) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9408965512754617893054) (lf 140753998184566) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 120956816359564) (lf 1135030264486920288) (lf 120956816359564) (lf 120956816359564)) (node (lf 16980091037) (lf 105565196386356) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 9445480638052814864392) (lf 942183) (lf 942183)) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3309943) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962452104) (lf 138548666662936) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147973) (lf 117661166649416) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 1062930883168370708) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093899) (lf 918828892922937388) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573461) (lf 138548935098396) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 1130531058946473992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 8560181054193896308774) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893331) (lf 112155421147203) (lf 10268893331) (lf 10268893331)) (node (lf 7084382990303170461848) (lf 123156845821996) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1827019) (lf 891820483057057819) (lf 1827019) (lf 1827019)) (node (lf 141304291885280) (lf 1098986069003272260) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 794649) (lf 6420169582758764707864) (lf 794649) (lf 794649)) (node (lf 1564847) (lf 138550545711156) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 882780299661443080) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856010252) (lf 7822194192156302082076) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59929625468997) (lf 139651667968076) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413930598572) (lf 891795195497594902) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95667109314694) (lf 11677491246) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772796967) (lf 9371810772940340330536) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232775721031) (lf 137998642118676) (lf 52232775721031) (lf 52232775721031)) (node (lf 9372058511608756486326) (lf 140749837434936) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 48929945346069) (lf 1144026468625399884) (lf 48929945346069) (lf 48929945346069)) (node (lf 94905178124558540946620442) (lf 900815588220796974) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 134148203937819) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 1153056753127964760) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 774702704026288152) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 963870381587415094) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 9445804897225986129928) (lf 15906676933) (lf 15906676933)) (lf 3408207))) (node (node (node (lf 1122313) (lf 83570400452632) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852390) (lf 9371756723147742019612) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121509793800333) (lf 17046683726) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017630382) (lf 130852890460196) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801155093) (lf 963877534855512118) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418967) (lf 9371954888128416448552) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951430) (lf 11006861348) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224653501) (lf 15570108504) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101715094462613) (lf 14228676692) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 82472499068936) (lf 8523604055) (lf 8523604055)) (lf 3162407)) (node (node (lf 96218610196615) (lf 7084369463003828371480) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 7305793435686459179020) (lf 16040927463) (lf 16040927463)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p26105 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6f461150999422070451947b390c60d7c3de87b290870bbc3d2c85d10861e9284bc6070e2a1b5a84ac1bf212706e44e550918ada0682847c2fb0a014236844908b836606f45485089939606dc50849c7938e421e0e0908583722a42841cab5036628ca840c0a501991a8625286a0906b211c41a507f839a091c012507d85ca07e283dc3b3079d41e613b867aa0ef17f4209c3dd082541d61ee8067082941ce3bd8837905220da838c29b06e941be0e5860b0b7d41b633f87588ef31de4835c8470eb541a633f881ea0cf1f244228758a0cb091414650638976418642787ed90861fb27bec6e31ef9417e0218408a0bb16fc375869b0a91416e2ff862ca0b30e9c1e443f187b60fc282bc8450f912b461728ad0a0ab07140ea46f38dc61bca829c6e3070a1bca828c5ff0c554136375904c944f05b425a8a26a09f19ec1228374a09b1a5c2a447a78b8e10d4310477f86521dfc42287a6a09703b40945049835a0f0c1df867ca08f051c822c58b036103562c683c30e390346068800b01a93e4e1dd8f92a0871ac435585bea0830e2432786f68e0f1ba41db85850e761c6c30383930aca1c1c31c8130a07b161481e503f8ab619247be503d8dd21cec81dc3b70e39329664d872319452a365468c2718421c8c6124a8d951a327c3938c9c951b1cac3988ca4938f2a344e381b714192a360d981bd15190f662b7870682631b9c38287070d2a17742df412b8256003409843d7839201042f282c5045e07aa050c3d906c20f5a04fc0a10012027a81cc04d080940de31f845aa06b02a423580ce884b01e421250339eee204a212c3e509fa1834212503183960bdc115820aa05f17240ea44c9898613242a4502d8bae18b280ac69505f61b6a003c00700024052815c04d02591ea680e87a8a0530e641ce81ec9ed73dac54e80b714cd409e07681588e3f1ba438f47ab90521eaa812c4a30a9120e621f90188f3f0014000879e8ecf211c3b3474b8e9620e2811d01d104140862f3804f080d407e40887c48f3f04143cf8522a03b211c3bc501b8d2a1b6a80cc6032021405e0778374a02b171c3108fdb07e5404e41187ff90521ffa20fc3e5083d40461f28420a01f1824308828ea0170f948054c3986ca0a4a3f1cc390fc54036374820d0c16183c38f500b8c221082804c60f0415401e0e5820ca00b159c3b8500387363d9a800c123022200927ffc10d023a00927fec5b50d753d9e2b68f669ff715a42684ff987ca10927fbc3e50c2210927fac39107a93fce1c983d49fe315b408c84d88fbb21643ee476990521da27eec6950d711e7e7ee87668eab1d543cf4fef8dce1c1a7f6c8470f813fae308820a8fe721643f947518ea21f8a3c5c84d0f151fde7bc88148e9f1d3c3fb4fe98ae23f9e1c881a29fcb1f14408877c9fc70e3c7da4fe18a463f7e3e08fdd908e1ff27b6c5711ed93f662b98fd88e331ba438c4fdb8f82211c4104fd9873e068a7ebc6390cbd215e42b868a8f331e64421884e9fab09141474fd38c0218aa7e8c5d70d7616bc31546358b461b5a319c6330b4618d27e7c5af0b6a19e27e6c5a30b4a19e27e5c75310a53f263368fc11f8f1a3442bc85710b220aa7e2c84b0c962144345882f8ea220ba425c38710953f0e7bb88489f831b942c0866d0e153efe1c783ce9f7b0cf41e74fbb86723dc27dcc0c503453ede0e681cf06e93ed612282709f67115c2a44fb186ca0a3a7d7c6e7073a196c3844f978dc63e5a7d6c6010c653e661d28f989f571d341e44fa981ba06ba7d3c0f503591e5e42687969f4b0f9c1f4854889df12842774f7b9ef61a3a7d1c64b04b9212e2af864b0ded1d5e122839506e91d367bc87b88a531b8c1c4864b0d1620ac41687570e9a1f7442586f70a5214aa7d0c3971f3f045c0d04f9d8346067c1cb812c9f3737a40738da09f330a641774f978abe1bd27cac11f031d3e4e0a281ac9f23175c3154f8f8bc610227c6c7770cff21143bf467d8cfa16b433f4f8b90c63e1e1e487bb8eaa1eea3c9c7550f253dd649a8710987320c442f493590be1e46418879086fb12542cb85630e4230e4621837d126a0e8c1e18c490dca19b42c0871110ae1d5c3db8f75076a2fea7bac3a306c206dc0de83c9152a28540d083bb022e2f4c1898ba496c70f041d98740926b30e47c08c43127224d42b18721035a06bc0388f750e6e1cec6238bfb036e06f454a8a151eda051409f8b2317a6192c1d28f8716c6036c0128f89818a04540cf4f878ce2090c3458f83850620ac3c7c8590f1d3dd6038837d188624e449a85630e4231247c1873d188e3dd450a81b3152a0e440d181a1017e03147c2c0ed00493dd661c85810cda1b940388939126a051409f8bd3075a1c447ba86450c962c8c1c78f8501be009412280c704e13e161c780a5015609c27c1c939126a2fec3a081b7037a2a5450a839f027e068c05f80c500493e0606b81ae9eff128c2694f7d8d161bdc7bdc82d1ef321344254f7790b2215a7bac85710be1d5c3a888490fc61bdc295c52b091d3dce19b8f71871a0f3a7b7c245072a09b21bec5631ee22c8c7b68a9507160df47b74f7187120dec7b7cc470e7a2fea7b6c0c90ee30e6c0d147538ea61dc27b5c0b3016a2caa7b4c5b50b4a0e7c2b981a11ece1c2408b86be9ecf04640d04f658b6a16b40d68147028a1b6a7b1c095031d) (q (ReplayFast.packedGroup 6 0x10142f184d28b3b18942ce8622a29b161c0d5514b899a3e3a8a4c06f083d40be037902ea27f16340d8513b88ae02ba890c5d50c5d446e23f90e6a1a3175431550cf9f9e1b52828cfcd20a142f616e86dea0db159c0cf50419cf60864734503f8c160822211c611084540be3018422a01b3e9489d4fc580b241b27dcc433219d3ea6371903e9f471b8c7e24f9980b244827b4c389217921660e5900c909b1bb47b4484b87123e8a422c3e3227d20f6217912a9063019c4224829838a40ba40dc6e320811c1e383903c903315c47dc46f98dc61be20e9c1c503a507660e281d883af07140eb41978322065a1f6c3db07d90fbe1ed83ee87eb0f6c1fa41fb86263e620e3c1c703f507ce0e381f2882b0f7420a41f7838e07da0fac1c703e920461df8fa88e1b1b9438647138dca1c4a387c6e50e1d1c2e372870a901f1b8c42546f58dc61bd2208c3dd0821105e1ee84168def1b8c37b47118dca1c423dec43521a11dce3de8772900f206c40347ef903620623f2c81b0fdd1f6e40d87e48f6b206c3ed47618f6a1d82400c81110011f3e40887ce8fb320c43ec476590621d923d7c84d0f5d0d7e426835e8fab21343ea480590b220123d0c8590f412036414883c8a67203c2994809901214ca405c80b0a6520164028532900f203429947af900e14ca1afc7af06bd0186030911aa1cf019c87348418862210216dc3e505b508360e5820ca16f072485b46a18dd61a82019c5cd006541de0339076a06f0f9c81b43d98dce0f6281cc3e320713efe1d98fbea0771ba481d5029839240a2128c1cd04a11c5e37487168e371ba438d471d8dd21c72104c1cb0411081e0e5820688b70f9c22d41ed839207b20f5c1c903d5079e0e481e683d307240f4420583960812202c3e30809102e1f1840a8c871bb432147058dce1c12381c6e70e051c06373870088470f9421142a3839e0a8a256c3e9095907960e481e48e131b9c3844f9787163e5a203c3e3080d100e1f184028edf01dc3b746a78c1a1a9a818c0772061035637480d4a0430f8c8104faf8ade3eba89fc477080d449625184fea01304fc0124275886a44fa0fcc5f3038e40240fc426f84de0d9413a50cb8d06186a3d8c53306be1ec440650c980c6071c89290c92195434601c90d0a28f01bc8a2c6092021450e31c865c8f63206c3d847878f6a1e1a885c219221545060ca8a54a27f00e43d38fdb21a1402683486208edf072c181900882771dbc09d46658ae2199289ec8150fd721343f550d187b6171c868513387ba44ca80dc60f05f2406a89dd04d0a9203d42564ff780f63fda859c0f10a91132e26590b287e70f6c1f95139838e07e2885c1c70be6442a89bc39906e943ce2ee90f2a263072c8985135805605c4043513389c610527f5c1cb05f23faa898c2f71fd544be0548548a25b01d47fc512b8b8a42e2894c63b0a91449e8358086a24b03ac0af813aa1ff13ec87f46a787ca01e427e84228c8f191c35348478ad2134a210c3e500de1082413c847104d448e2e784b90d51448610b911f85ca1dfc83e47ad90b21eb41af511d8d2a1b5288dc5f5090e104a88cc5b50cf5211617190e68f931f2442287fb0a45445e0e58fea903b1b2440e8786813b05f404e44d9807e025a26ac4d50a6e1362884c067221144561c7826a8edf1dbc3da880288130f8c20451138ada067a888c5a50cf5443e2eb910d8c0218b23b5c8450ed5442e17181f8a21317e423f907d838e41f23e0c7c1096a211c3fe8526a20f1a741ba510589b61b62881c0eb027544061788374a1c309dc06f447fa1c21f3a237c47f08de152287fc4f50a9143f642387c121a9210602d85f885fb0bf41808374903b1ed442045a1908e20742d047c58ce232a2105c1cb04151d2e3a587c4a1f7180c21f85d90c6143e60e3805920fb17ec83e50f787b600bc1f950f58c7219ea813c17f204d435e86b865ca1e71a5437d86b8a1e31c5433e50ef849a0dd2835d06b0f8143b601790d4a1d7071c2fd82eb03f143a62eb86bea1cf071c2fe81f8a063181481845f987ba17e42708414a1cb0f0c2c681aca1c71b6436d8607207943864088784a1bf170c31050dd8c0e1b7c2da8680a1b7188486cd057103d435e2da86b8a1ab0f6c2e784b307e5417e37f83748a0f0f94220905e8a0b141429e8506a01701ec80550d38946140a868c4b507e53e3e1f18f8ea19f42e402d875f904a021c186c8110ebd0c2e1858369061904de01e909e80bb017409b50cd838e432a836c1c7042e07dc8368086a19717cc03181f8883b0f9420e50c98f061db6414876c85b701d421042d785b60d8c16b4feb80f63faa863c1470b16140a862c4490bb218aa861c1c9008e0792860c9fb064a2e7a85fc0ed024d1b0e3528aac8d7b1b0c2d386bc8ccb006c05f8f9c8cc719942d28662a17b1b8c2ad80b72082193c12e90bb90a21e36418878ca17317c431050b78bce07b285ac30305f608e2859c4c50a9142c63368528a15f029406550ad8d2a1aea855c36105eb161c0d742f385ea0bcc1ba420d87760efc10650a987720c12853c7d5109a1f7a7bac2830dca3dd20eac5df1fad00ce0e2803304ae0752852c695212d428e076812ca143029406f509f814a033a36ec6e90dce1d0a36cc6d90b5e1b727d3cfa70a9142460889090a13b0f8c2b085630815426684c909b837e) (ReplayFast.packedGroup 6 0x17bc31052df88ea101a96ec21702f6021a312c6050c491876341861ca5b717fc862510380ae057488147c989c21f242fc52d98bbe177426752d78ada02b4052854906ce068a96acfd9008a4aa20aac15102aa0092356c6ad0d6616fa963c24301b24b1a0abc3bb0b16055c0d652d38b5e168c35f52d1877605140d452cf8b16051c0d552cd89164b2e3a887f8a593162c0a381aca58f0ebc3398f74a58b0eec0a981a8a587178c8a5840904bf03140d2425b84be0d3412d52c1876a0f0c3a352bf8aae1a9437c9061257d18ee31d845a8e0b0e7c38252bf8942143c25f52718ae649c2954c57325514af608b82d69d2f0dec93a4e719b263a5c10d8e70a55715cc95542958b121c6a148c29506d60a42889c11922251e4e1cb87929037153c919881aa577128440252b9896630f295bc11909a14ad63259268a567052c0c652b18bb607b2957c7410b354ab62b38fa0a557045c954c39f03414a9e1cf8fd908f60f62952c67305054a8e0588466a5430edc39d928ea5131594944529f8162067294ec2431ed14a6e35282b4a5330ecc7de5297872218f294ac3931fdd4a4e1c9873d07a94a4639d928ca51f0e3419c83d2a4cb01cc102484fa4ca213a946c5850b354a2e6f881951c6949ce3338fa88f27045c0ce448f85061e4c247438787663eea05cc38701721a943b9885524e547a62ee91e90cc14a2639e8feea50f156c37b52858d3612b2941c38d07a54a0603b8204a4ff158490a527d86ae0aca93dc0fb033949e60f392778bca1784384527584860972939c64f0ab61be2938c39f1fdd49be2ad881aa4db0e7c7b3526b88a6119a934c72b0752499e336858110ad49963f684bea1530804854526387521c3a925c581249518f61d8863ca4c30e1435286f4a4bf0cc41e7525d863e0f22388c66f0e21496e2ef84089f573eac37a52598f6a118a92ac56724a9495e2c287370b35495680281a1008a02f40848024a4a70e143cc86f4a4a3159c0d0524f894e03e2926c2131d49492e3368710a49309ac2f081eaa48f0e3c88c5245867a02240c65243876e0e3c39c83d4a483045c16a523f83b60b4a91ec38f243948ee251850097a319cc5e842ed83e20bb291cc453091d48de08f82d4a46b19bc42b52078b4e481a919c8530fde165242bc8570e2148c62c38f928f671b9436382990f6548be306841ca45b1604915c453244548a63398710a44f1b1c64952258b5a18aa3ccc7990569488e38887e3091d48861b7826ca2330edc39d83d4a1c7438c3039118a43f04940d04abb8c9e2aea403c80710c112ee3f684ba8f671ecc389521d87660f5290dc56722ad4866363870ea42f0a643d652158b06166a05cc3810aaa02e4909c101032d48462b0859aa41f0cf405047e78e760edc7fa462f8bfe18ba103c605040d1e4e3c987e6a41b183421047b58f6a214a905c26b04921972904c5dd0d76481e2da865c9ee30ec41968f7083cb012c0f252058bb6079a901c5670345480603c841ea3ff0ec419983d2a0cf016421885fd010e419c20a51fd896a149c3ff80390f86466a817c173096a00e47f083f2888f111c81747a9a3760aac3d451fb808a04bc0cd85489f0b01c47c251f98bfa07da89bc6bf0d720a6c89b51f781de0a8a8bbc07322ed47d602280cea3e7161438d51f180ea4512893d12721a9457625c915ca3df1d44405503f80e640fa8f6c30d104a17cc31051eb8be61e9a8f4c5b50d7d479e1c883cea3cb28e451f87231481478e2d79118a397179c8e551e18b1606ba34cc6990545477e02585e5059e07aa8eec58f0931476e0248404a3b30fdc24d51d78bce013c20551d58c8209428e9c02f010d47462da85a50d7d473e2f68620a39b088c89851cb809e1022082c10503ad461e13d9186a39310f442251c78bb21124422514b809a452a422c0491089471623391c38fb2202a8e0c2c303d520e603d8838a3770aac8dd51bf80f240628dec5d307e146de30191b6a37717440eb518b85360c223d4c7a9065104168c58104a373083c31951b788860b6a8dac611041146ce302862ca36300e415481d6a35f018c1719138a35b1fb440451ab8bca07aa8d4c5350a05469e2d19010a34b168c0f451a3823e3dfa8d0c14101f1467e2ed81e8a33b0ecc7b9432b8f560caa8cdc4b507e546662f381eaa32f0dac138470d8f661c328cac0430896026a8c9c5e703d1464689984e30f91463e0358181012d463602081e4a3171da43bd5189822e0e5c2b881a0a30f17cc10d81f68f471e8c177513580b2086c89a51858e921cfc1e5871ea1c317f4033867f21c207da8bbc28b0c16401a81fc28b207d44ce03291328c7b0ccc1e7426586ea099431e9176a3070ec41e851818c1e08228bfc24d0b7d45f627286c88c37208430d46fd8dfa1af28bdc4cd081545e62d6865ca2ef029c12851759fb6186a8b9c3b507a9433e30390cea2e317fc8b7415f896a057c291516f8baa18b28b6c3bd06e945ae3ff87cca2a717e42709152a2d3159438042f185e20562885c06322151f063e087bca2cf18247fc51658ac213428b1d0271c51436e2f884130b8e436a8b0c3c322bf16340d741f98b8e07e28aec5cf07e5456e73c84e51d05456602185d9080d455e1c881a0a2ab0ed40d451538f9a1ffc2925151853a03e2820d0411ce5453e2b8819e8c4b08b43174623880e))) (q (q (ReplayFast.packedGroup 6 0x43be37690eea7d3128c2b483f7099d4f9e2d6865ea7cb054c0a78024a7c74f8c03b828ca6af1bac9ab53e385260a349f0c60b04154cfe99f8c22a04b15a481253df87864dea8eac00901bd194e05591d487b315cc93893cf0c72035212fc56f07b2194c9e741df8ae20e5c12f4121872e04840ef535fa6620e5c2b89189103219949af932892933e942b88948a7bb0b442f282d4891f0ebc06c86730b02114c247533385364cca9edc03f02514f469e88c22a54b0ebc06c92a485070ebc3378282a7b30ed40d753d7876a3eea9eac21d1d494f4e2a2853b09a14f469d08ca2a76b17fc9da53cd8ae64aa41638708a49b4f3473d924d1b514f369e6821b043e39a2911c581244542a6034806d051905260a490a8a79f1b9c98980d50b1a181c9cb53a3a746308a9e6cd8b042a36529e5c3b507a54f2629f80bd015d4d1e0359346a78f36bc6d986f11b554f160d68071035d4f0e1ca8121018606729e0c09725fa00fc0ce53bf9eee48629dec53d03594eee85081a8a77332d468c82211a414ede82d862d276b180438f427985be09e29d9c03d013104962b681248e3318b482d86010e314ec630086d6a75f01a48504c778ce631c2386c67118ed0aee15d837484f30eac17282790e194eb60358158a75700340ac518180da46029d4c06d0415105e3388416a74f109c310536187824d829d2c57f0e2113be28784eea67f4cfc6505073a0e61aa29d1ca33064a2bea9d0c72b19354e7e0a38188a6c319dc33a9360a73b193462c539b8c8a09729ccc117255232829cbcfa50261077e0ef82d0a72b183c99e53938d6a4d029c8c5370a0148a62c09228a71f01a40388186820f052c20d85048207041c0018102a70f14dc2a18482a6c7047c14e924ea57b073c9b14f9f872a0efc3c98f9f017a030c29a853b10224e1401242498dda09241ba5241872e46243c98f9f0a6a152c37a86a324824af41b49386a013050c804533780d2026a064c0c9266d4e361e180d722bd493e09f924ea717103c2455389831e0624035809aa70f06bc023909ea70b0a743ab536981ba4da29c1c1e102360b5a9c0c74926254cd693787b52669097e090825ea6ff4dec3c9537d83c242029bdc1af014a4d4a9bcc58d1f254dde648850f19094dd60559352a6e71ae416a5371821e0484012536f97de0c6c519536d816a1f6493553358ab6193c99a536b88ae4d4a888c5a3222145fe1b7836522fd4da606d8024a6cf11d42285365835a3e9c0ac474b8e964572594c64b16514d8e14e8024a6c30e543ab8fb7053e16fa99bc57103491b463689336a43f15c41cb921f10320684408866526bf043c012535d851e4d6c14951f5834247d40d1517f9f6e45fc1ba519f808e467a9adc07304154d660d181a1008a427a9abc29f06e94d562d385a30db54d4e0d681af26a301c406f534f8092102a9a6c01b02b14d2e34d85bea69311ec24c534780d244fa9a2c06d040909460558250a6874c4c97d80d4a6830fdc26a42b7856e0dd299fc73119354cf62c683c30e3d4cee33b85bea6730adc13953378d9a16fa98cc56d26314cd605b926aa65b193c996533387760dd2998c397243d4cbe3248f7b250d04961ca812501920692943c649250d4cb605b825ca657045c1cb81a4a6530e5c0d05235875e48d2990d31f26414c561d99314a61710ac9855175887645d2312c44f0c494b7602c92dc8f8310d43e041f9886a07e286dc42b21b519960058664a587178c9614711875e1c42865c5ed21954c9e2e292e0a5f3016c97c52bf870a4afa963c581258d49061cb9240a3d708648f5523f872a48fa89ac43b2269461e02c9186a33700e48cd42f181e60bc290cc3ad243146f601d91bca3f3019c8fc52618aae4982876c43721d9457601c915ca43f15b490f52578aca495a992c3b505e90afe1c88f6684d3178413440ef857e03ba8bdc5e322f5464e0279192a5130e4c94447058ae61c128acc44d22b1108e03d8422a16f013c85b53238dce0e7c38486570ca6152425485bea643163406a93131f26181c36d531f876a4b2298ec5870b354c6e0d192d5019d4c660d081a3014a400298bc123034948662bf9218a587100c2b892c2a4ab0e6c92a53159f620f42989c58d07861c6a988c4530aaa14ca987c14507760c120edc36f06c6076c1365221872a4884169530d8cb60f6289fc3c3227d11f622982430f6109a6023826903d911b6236847d0a914c2e01785c71f7217c42e390b9005e208440f8fed20ae0fcc28792e6841b08340d6435186a20d3c40552cd8afa128496684eca61300b42e48fb881df03bc34c51758b8e45d4876517b809a45ea865c5c3219507e610c81f8a60f01ac076817d02b14c163048678a1af177486b530388ea197283cc5fd00ce19fc83c81f6a0ab00ec2e99054a1a3180c86852e588924b928d8c5d323614c062e383f0a5ff10f4891c47520412f7e0238bde8e971d2c8914beb82fa025a5efc5e104d207a25a8cb5117be19cc5f552fd807a025a97dc6070cf504162e882af02093e367c69054a5f310b420952f7807a026a97ac2c309a54bce2af838b0ded46d603d91b4a5e311d413852ef82ca138c83352df8bbe010c22592dea5db113c31952bf81fe4afa975c44123e13ff67fe865ea44b17549128660a5d317fc33c52e780b61052972c5df25bd4b8e2818ff8a5c3) (ReplayFast.packedGroup 6 0x1d140fe9161262603544e383c30b1a06b409f8f650c0e3e4c96486db0b7616f458e899122ee169c37486530d3a0dd41cc943d15b206040bf8695047618ac5b7805107f212625b7c0d10ade11ec3804b1da6d24bea56ccab72052023c0238f9a956f08e411b80950c5529de53b81b717352ace15582a91c712a861e1935b22bd097e3748fb704bd298e079893493231d1453181fd21061d1498980d50b1a3e4c1e192c9146a2644303864b267e3d9436d8f150b4e197a528cad9036e2942531cab7036e309251acb1d036e298a4c8cc21036e2aca49ac69d05451d163a281fd076e420c94780d50b1a45840d6903f0142060499085a70e32079c49a4745a41e420a0fecca303fa1d1498684988e8b07f4550874524e219143828a3507522644395926716de4aac1cf86e7077e3edc9648969165e2be41bd8bec96df1cac5b749919fb202c4954810925aa0e7c373899113262cf45c98b8315f20efca2e80ef03520dd412590089727090c74b87890f1e4a92550ca35036e2ad209cc3ad0d8e04e43d282ec87070e0c5504b29a14e48e257cd2a90212517496847458e8a4262550c559242528d63a28c22926b493457d474583fa1c4e1c9917283fb32840fe83110e262a3464d8aa107520dfc1e487b71eee492c63941fd8e262a3457c8a350e8a30940db83a9156e2e4c63a924b24ce218c3dd9453133e2d049ce837b23120f245dc8313063e2fc457e92d1126a07f23a2c745154206dca298ab495431c4c61148c78ae23e223a2c713146a2be45468b93077e4b243a288c7036e0dfc5508b2917c231a45f692191f864902594c37f0752492c933886316523e1a5f6c3a917c231a4a2f8aed9f164862463cb1d0c96309a3a2cb930e2628d457c8a8d25a23e4c06b80db0a6a2fb40db8aa11f42231c3a28363126a47d23a2d2d1151a4c3c0fe828b0e8a3c643368bab063e2bb249ac1cf1269231e46392b512d12a8653192b515412fb658e90b118112e4e3898a8d16dd2ca63258b29285646245874a358e262e4c61281bd14692ed62c0866d24552e4e57c8713138e514c3898a8d176a2c746048b930c9619b41a9868b0a5220b4071878b10952ed60de89e1256a28725c9cb1d1812192c9334af98e2630840db81bd07522acc5188af928a62e4a3a6c37f062649843a6905897272fb464e8c2106fe2a3459e8b93077e4b246388c8f266a218c62b87bb231250ec1e44b93967a32746108a8d17061d14121943b1ed2462462b4af98e2630840de8a31036e2acca298f930a6a3e845da8c7125a232744c9899118422a3459e92c7266a2e0c62b893503fa1d1418f8af8926b0d8c150881926d11c4ea208712850324d41404713a8d2326c1da928f28d6328459f87130c9650245c983ad286550263899408a8d751a419980a0a8130e143258c730cda499c294868b06a6038ca04882ca5070cdc9415469a7fa420aa33c14b00d20632064c39b0191519610d8eae852f0a5c15153178ada0e6c0619316a8c7162c869546184f63aba15ac37905692dbe33e8b6f1e31517e5d5831317c14e76594939d1681517696a9368a8b70dfc7d4543ba8762ed23ccc7990df14176306905ca6d714fc9b5435f84860e041af46f9870a1be2a2cc243167d515e95492d5025951567bc9286a8a73db424c54519f9a450a9fec39122e531665948c591682193464e4b29a7fa192459453fda7fa2cf2986c39d261950e6a1c8bb693373edc1ce899aa89f0e741ba41fd83fa0cd498751d98ad24764241544d8bc21972368c6550cb21b429e7c3c30dd23edc9e78feea897006c00a80dea8930edca1f53cf8caa4f3a90bc3ab242d049e0228126a88f1a7c25582a28cb70e7432d94131f5d50f6611943d17dd0ace14c82b2a4bf4b2436c5253803600340664ca58d4a155c07f925298ef1cfc91e4713994a328209ec3b124bd04e62bf8712800b04f400281388e1b2dbc3868b8696df31dc5c1866d16dd31de3378c76a88b00f40664fbd876a3ef2a21c135108551061da943f871e0f52a1ec313176d323e64f9219191d3f1621885fd1f890a5e7e78296a8770c4c5f6543998460c8451954378766497aa1ac6950dad50ce9338baaa863180c2df470d8e1a327a184c363061150be34a92d30dad50b62fd81f6a8572c5c1898b1ca853129c25282a28ca70a243294edb9db63ff476c52a5a54a31c2a13cf6525f5210e1d686c7108648627fec5dd1ff94db69b688509f6b09147da942584da508e02382858bb607aa140c28506a60a02a10c5d70c5a16bc35d541f8bb609baa0ec03f024d506e09f82a2a8330eb49255199809e4662a0bc5d70d752f2ea0b8b93063e2f2aa0bc31506322e6aa0ac00d002a025aa09c27104da011c8d55411888a1402a07c01d001e03329fdcbef19461b1c6484c279796309c9fd8c20a81b0ea4925533b8cea4cea9d5d4072756033aa05c37b04b950263c5825c825300240945407802600240674f318db23cc2a02c3990d6a15ac3845403877e4f0406e806b03514fae9f5804105a1500621391bca6df4dbc61153ff8b5e18b283dc38d20f54ff63278c56a7f70eb49338c088de7092c05f913a84ab095437953f98bb6175c16b53f78b6a16b436d53f589464fce1fb8ffa8e8b2a343a28edea7e3177432f53ef80ee0a429f6c1cd03960a3a9f5c2d127ba07a2389c6c70e25)) (q (ReplayFast.packedGroup 6 0x1b625e8cd35085e34ca0fac00703ea0004117822517aa15042a2850906e20db41828bd11a9e34cc6858cf31aae0b8c2728be897ab001c00084270a8215142819148800f0db45ea8041000d2f5600081f51a3a2f462178d1e952f2a5c215842f1a852a5e6a784351a811a9e2148d58800300040fac2331a41000699c822f044a083c000405f9a66019c683400780d6111404c92c92401000633f836d06e2341468c85f3221633b499188211fda1a9c1838d2d05ca41f487381f500be347466786e91a3e000468d844125d62f545e88d24800300040208275000e435466b84af1a4e0b3c0be90a28d4f19fc68c932310423fb48858ced20ae347c54b8d1d088a1a9a54bcd19221633b41b3836d0a761ba48fc90e720ee41d413b82dd09b643749838d2519ae19cc3de8d1b08960f3c0d08bfd036e2a5a99cc2250466083c40f8d211a0a4c8e2f9862121be171c69192df1a354c6e2d186d4a61b1bb437581c907c6179c2df53098b8e17146a552d9a39612548eb52b78bc63dfa931c72d24c542e62e3842b21714a961c8819c8c1717fc305823a8d5312cc2e786a88e970ab43a5528f8dd24d822cfc587076a06b2291d19109c6167c29186a9106a1ff23abc3950eae092433d409d80d600fc04e44fb89f648ba3bfc77f21cd493e7848efd08523bba920c2dd0cfe439a91fc069013141d62fe9074a46f0aac6d741d980760762915c569099d04a600a81289fcb00ec8dd8fe507e948a61c682d307a52b263268ac89eff15847bf5213872a0dbc99c47f78abe16543fb8f96a2534b6432e86ed2251475614c9442a3430a6c1979236a2e30e3c31e516d877e16348b081ad027e4da28afc31307914316301841c8d63195c3588708909f4984352884e9dbf3b7c21c84331dc1420e08f9392a05315b495b4fc38e5a4e827cdc21f26110436086924e9f130ebc9144f878ac24c727b4c57326451ece1d687b2853b042c14e4c1d814e0dd260ac0130012032a5f6c6110b7d190e60a850b183912062408bec849f093c3214edf9dca10b47794ec59b52368c2158da485a70da41b082d2993b072464e4ea5872a09b49be82709d2f15cc3844e9181560dd2350c29f0d4139be1f485bb0b621b5c27f4d99a6e2068264ec1cd04d9323e6478dbf08563722647c43308723cca14ec4ab053931d62b98fd9014a4c6a639c5d9081131a61cc93cc98af1b1c60d4c279932142c64546ad87321ab43844c2585ca2b52610ce791d46084c6d346af8676047c7b1429d853a4682350c6af0d412a1e0e081b9150d30260e081b91495300e99e83c30d4e06b25f8c5df08052fb62ef934e979701bc020809a8583010499b42b785820ada5dcc6e9053645b258ec17d03592a865508b1d042a087c6cc4b1d9b22086c7374aa19d2237441098ec4938f163c4e34a77922e28b42858a2883b7076c19d923e94c7298c74e8ea504423652531ca631b5208646d04a638436085c76b49939326306a528c5510a9e300a4cfc5af0b461ae2176c3ab05d9266e2a8854f0a9a313a4c9c50b182525269ee937282bb394c6d3815d1c65245e28985191905244e2bb84ea913f144c60d489d80264d3238cc5bb0b521afa12fc3c304bd1b4686181e503391a767b386be85ff15cc9cb41fd8cee1b6a090c5e50d75014602881fd0dd24c4c06a858d0786199c30393fd07b245840d681210da24cfc17f8f93259204fc36d869d0e320e5ca1e83411dbd0bfe02893fd03fa0f6499f8121078616340d6931305fe4e8c17d8ede8e333edc1ba86410e32194a090c12103fa0f0c2c681ad22c201441ec93fd2626035430386670dd21b4417f92c9027e3d9436d85bd163a231c24c42ff80a24ff40fe83d9267e1ba42c680d50cce1b441e193c526de3b7c1a183971f6e4d7c24c412180a24ff40fe83d9267e4c4c1e1858d035a0bfc0a782fb1f26458406a86670dd21b4476f9439072e04847db83750c822c721ecc3c30dd20e7c7db83d88e332c74381c0c3022a0672368c949133e264c48b945b133e264c398891687f30bec1a141e185fe298a028c1fd07f229dc4e3931301aa16341e19161035a181c7c992c922ee04fc381889d00a229447b286db163a169c38c86d115b20d040f0924c8da307f453b83c300a20fe44e38703113a29442c68f932626035430392c90db6169c38c869522c206b409f8f65163a4e0ca1e86d1267e3b7a028ca77113a1c0c4e381fd078616340d6813f1f2603548b0917725924c4c30383f91eca1b6c58e85a703ba023c55b823b02fe126486280c700a1227644e81b712251c0e44f81b7122d1b4637483c30dde266c1ce820f2626035455086d117963a7476b820f042a086c7398da100821c0a368d30d073a0354989820f028a4c3c89f836f0da209b48b88bb88da30e743818011008e1b441384703a35607ac2f08702977349341358b9b807a4202550c60707861634550903f060606c25c9c00b23a92b660c081ac94ef0fe4a2481fc946b50549d649918082025a3a2cfa5269615221fcc1fd0dd226443a289c7146a458498980d50b1a0f0c32986071f264b241fc8a510db6169c34e837507320d040f38a771796074473943f983fa1d148b080d5138e16347c99177078606b496493c52626181c32989910dd21b6c2d3869d06ea0e64a1e8ad903020fe485b82311ff22dbe228849a87f3) (ReplayFast.packedGroup 6 0x211468288b184323462422cced104f0104000918e8f0b1b9c64b8c830d4a12cc25b8bb305863372113c785044e34b23c2cd1f0be205bc4138d1b09661e12413c0010ede33b23c2c16323211da60b39190890b12144024763a0ae19fc37686eb0dd222c457385bf0c1e181c6848d4920ee19cc8fc474b8dd61ba430782f90dad1a9e5728ae10d4a2b2a340c0410586060c328d415025918de10d8ae2844b17941124307860e085c5684617809647022cecd3904423302284c5db0a120894113c5450a76133c2a0840d0d8a13fc68d8d1f044e349a284c5db0002443469643d787ae19c43398c4487af30ec3378c36844f12cc2708c82844b000437586e723be4f4c35c416f82de109c11342238dce1ba439f416f82de08941118cbf1aa210c428442858ed21d8a0b7c223044a0a140b78cba850b10cc2ce4225844600040208225050a46641eb8a971aa10f5e0008225233201041428d1b08561a9a112c4270002027c1118d1d044a056c152806b00da185c21783d71a1a33d417182190efd0f5e11184270a76151454b8bd123960f5c97a4617884e3484113c0010c65089602084270002026a111c42704461a043a54223844e07d41118d4503ea000411291928447089c213843b0c2e088c10d86372016342231bc1c90bce048468242239a864c343048d5d261a17ac2f386370c3a088a31bd02108ba00048c982531042209c3c286370d0619423c2d2ff1ab5185e11383e5081a1bb42a385410a7607242e086170b86048482e8cf31a8600041b683712332355416283071a6a30946b0474b844e32e421380012326179c1b9836725fe1b864228270844f089c21c8427086a32f4340c0011795089e00081f50d0232fc2138bca83eb07242ed8d10800307d41138427201600022cec43b1a9d089e113800180023472113c6e11a2a07d4113820f0392184409085e10bca34842ce874b1a4516760178d270b3a347c87e88208e971bb437486830cf23492370cd1b000207d40e485e7024234721e8cd651a8a359c67086930e95048637686eb07ca2fb2000c001024232d20b7c42f1979048609081f5044e3482090c20f0be210cc09085e702de0b3e86f82238dda1b9c9818d2282df07d4090930d0c1e207c82b8d16824307d41118d1907a2346c693805b041e1bac37385e502420b3c0b78b510eb63fb435c84af17a905be985802f086617c402d86e102de32bc85c90db1042207c7f6905717aa4c049738555094212fc229857d2359048637586e702410f4668d820f03ea088c219805b225620941868b5102ea34620facd05000232d41e887850866344c33f881f03ea083c6a0912b1a4d1e16689867f103e1e047f683d103ea083c3c28d411a36347c8768d2697ab171c21c90f68f0b1bac373878517aa35523c2c6eb0dce2f542f98d6d0f0a10f468e4d6da74e448a3c2c5e706e60d9c29d85452396211426982710f09344e1e88d130876347a6aac5c30b8a35b497f8d549a27083c0fa83d11a26335e2f980591a36171c6a08d270c42171c41088251fda0c3487b915d16a212bc66b815b00960b0c09680ed02c233b26a0c6eb0dce2f52689c3d103ea083c37685470dd6150429d86e703920f8c2f38d131ae2417469693271a8135c668986eb0dce34748958d4197aa349a689d30d103e415c6898d250c12181c68e8d179a5a210468f4d13a30e3336667881f0be633340738cca999b415c2f391c9014a347c68e913321c201c46764bfd8eb2415c882907497ab0b140904785858642da340c4371ab111fe376837306da1ba430491f1051a1a021e8c1f504623482112c5e7044a4724666422586e60d9c05892ff04e107d60fa8001047907d668a8d190a820db41b885450392176c68881f50c02189c183822509fe23fc37386e917a6311c6248c43187e1c8c3638d70844b07242ed8d111a3a0dc41b6830706ce10c447f83d11ac635845fe8d0c83eb07242ed8d111a2a346411280010dda1bac98685bf08fe350401781f5041e1bac37487850daa1b5c0a690dd1a9d1e166858d5721f21e1418692dd1a9d11fe23f8d2d06e20db41838bd50dd226e437389b313521c8c47f8d1688ff11fc216820f0dd61ba436a86d709b6053416e8d131a1a43760bd88849a27446c83a447f841e1bac3748d090bfa344c6a686d50dae136c16e81f521ce11fc9734d139a26342268ac0011969344e1b683710d8a0b9418389049a231bb437583e5286133ee0bd816f19bd2d962e18fb896c32d943368b6099e7342468592ff1a21339e37686e926092d4621c91d28c3b170c30e45099ab210cc65e422586e20db418280010a82151411e8007044a17fc30185091a5a0db41b883051a3234741b9836d051e1ba46798ce71a260b9c2748b5099e733b417284e917d12ff617286e70dd22f345fb872717f108960e4837106da0c14000823d0bb6001c37686eb261a08942df4bd585ca241247fc367045f0db437386e9079e1d02112c3e506e20db4182820f045e32dc6838cef1a6a34cc1128d30845f15042a283e50a1208bc6738d0b1a1a345427082e711fd08be1f281f5045e33ec67a910919e508be1718904844b00bc97741f583ea32f46a7842d1a8507d60fa8cb9086235020fac429086e32ea003c6eb0dd24ec2000c225045e0004213800703ea48341b8836d060a150437485450a02)))) (q (q (ReplayFast.packedGroup 6 0xf941f18ee5085e3b82353c3e507c61a9c92746e18b0e159c2cd46a78c6e0f941e38ed307c610a476846378bc20f8c31b86a68dbb0efc96446c18a6a0682353c3e51de11a062f2849a8c6f3bfc2158ee28c63109c2d885a90c6118461f183e50c22178476f461b881e25a2308c3e307ca109c2d885a90c22323c3158dd08c2316a42d8842707ca186c21486108c3716a42d8842707c636fc1f28dbd085e18ac6e04611886a18ac6e545f98c9225522f2c3e707d2165c2cc85488bc3109c2d885a90c5516762af925925e50c7e1df81ac85f30e341ea42d58dd216147d242cf89720fd2081c19502d6040a160cf0709d2394a113c181275907d670d80e51b4d05be76f8ec482cf1ad48d041258712192c2a886f6824348c492f407b81420f3c1c9873e80c3161424d405f80760fca000c07b0bc2017c21e800080bf01ec23a8166800307d4090805f059e0494000807b2332018416291df261a05bc37583670dce0dc44a485eb054a1b9c37484af044e2bec5828b030e4a0b0467d85e4858332c46608cc902e6437c36e8823078a0caa113c221043232c465d8cb3044e183c66341f5800201ec027854106da112c160809b00d606c2090c07b0bc21124690405f824a000403d919900c20b148ef930d02de336416a8cb7024205c469b81f50c02181422482f91a7a017c8e584af0f910b56092800100f6466403082c5261a17ac027816f0896027c5e5809b2396056c699806b095e46446774121800201ec8cc8061058a179c0b781c9196e0b546998121087a18dc68342d5800201848ef807b23320b1466c8cb7005604940b885e707c605bc37686eb00b60b5469e88410f921f443e784af0ec220948eb9135010e11d4683859d20de432c69d42d5800201848ef807b23320b1466c8125261a05bc37482d4859f0494000807b2332018416291df261a05bc96c82cf2042112c224843d02ce0c7c66c8d391a6e32dc699802b0b8605c49dc8fb8863f12bc2c782a5063e17e46588cbb198205cc1138527198e200430388252196330a2fcccfb044217967ca89d6863f338465f8d5102e600ac02d87c90a4e359c401860f0ec24b7468742d58c1e341c89a821b063d0b3e2a0853b02bf0df42cd4125800201ec0b7812502be125423a837d1ab618cc6b18d590d12310a0afc00100c2477c66f807b23320b141678d34824b0184000807b2332057c8ef8cdf058a34d4351919302de0494167d0210896112421e8cbd1ab2353c0b38cfb005608845b28d5a824b049437386e907ee2a546208c49188e15ec39287f682bf000403d919900c20b148ef86eb06ce1b9c1b8894880c3000403d919300c2179c30b853b0a8a134c8eb847708ea057a030c07b0002464c1b9836700c2475c23b92f080c3346403d85e10892348403d85e1089611249dc930d05aa183c303843d0bd6179c0b78cb5059e347440f905700f605bc6928d0500c2333216ac07b0bc210f4224844b000246641b3837105aa047c2a0854509fe4ee44eb8af702ea331c65e84e119751786000807b06ce179c8c9837322461b82291cd1d1a5a138468f450980ce17e223fc6c716090c7e3ac924117f90c1e0bd8f9882bf0dcc1b3827080f701ec0af42f99a660db41b886010c0a355c1838d0a80f707d403d8d20858701ac5f5407b82be01ec6738d2480f70b0c2e1861502de1a0c2f682f902be01ec68d8cb51a324ee4017831f0c3e3fb4412830d1a3e45d43de92dd1a4e00040e485e523be11fa18fc5ed0d06170c0b7861a80f7057c17c816f196a01ec682821b19ad057e0af8d1c85f3057c68e8001063d01ee00085410a8a184488b807b239a0be4971447f82423342161c15f1a3a07d469086ed0dd24c1416143d1a01611fa193d0d51fb61e9a161c1c905860c9c09085e11a450c9e0008d05043632d418fc44517950b0e68d82c30b8e05bc8e78d24858705bc00088211fda348c5ef8ccb006a4c0422e8166844b19243258b2a82cf1bb4373944c82bf08940af85f102ce347c284840d02de0004375853b0dce1ba42a281c9099e4c241e88d4b0c42207c41190570f5644cc6788327096e337418f845119721a9c42092e7054a0b0c6a684db0a1e34c43b183290b4642f2193cd4b0a8a14ec267816f00020d9c1b88ae108a20c7c66e8523064e34c2291c18102da27421e8c15f02ce347c98585f102de0f4425984b5198a339418f87a719f2207c82b913287a3151429d84cf02ce0004579415f82ce347c284840d02de00042a0853b0a8a351411284cf1aca12cc570845102be0f4418f850119ee138c57743d19a6e35941b3837119c20c9e16a82ad1599059e68d850902ce000437586e727720c9c2f291df058a4f4c36043279a3e151429d84cf0a12059c206845102de4ae46934167844a059a113c17309c21e7c3e441678082347c284816f00021bac1b3853b0dd20dc42a284cf044e35146b285cf02be34dc0b38cf7063e0b5467083d103d6466c0b9902f055a168c3e191fd09b61b7c3d582dd03820c9a18fc06b000205f44c841679a6e12cc2e7840d06ce15041b685450266138c0b385010a460c7c1e78c1082bf173c0b7868119c2466c3e187ff104e33dc271815e844f089c693468180021a02113cd1f0a8a14ec267840d0a82089c422813309c614043c28d1f02de17c44588d071a1212cc3b44845844e) (q (ReplayFast.packedGroup 6 0x34941b6828f0a8a13fc291879f8f3e1f5c5be866d17011f5e339867119291e7e6378b6d0cde31aa1ebc3d716c22d7a003c5410a8a001c84786eb0dd2180436a4719807e01ac0be80988e2f03c47d3870b86c2068236fc4a3099d1a9e4eb8acf06422b72318c6310d4e2bc42898aee8d4f14642878af48c6327444ea850b13a5008e1dd8145065e462a008c0231332070400845f98fda1f5a242c57f0dca12842a6859510263ddc3f9870f0e1613ac1aa84848b77161438b4011802224822dbc671247116c61c5819687cb16341f140198a6a4d4a008c8710046266441986310b6e004400c83e5004626647b682bf071e26a44dc88e1116a15ec1d7866f10ae19142fc857325561c622d4c57b0e210066008838f0b6e16c400c83b3048a4a64447935c803300442d880190d4d0fa671094611e310f961d98fd487c71ce481d4011802221c200fd041112a08449ea4011803e16c42dd8631263e004436a879e80234c7c31885b10b76004436a88c0802318c498f80110b52007c0f4802313320f8c1f282bf10650f964cc88d7114e16c42dd86df1e5e3a54764821111710f8e318931f114e16c42dd86df003e3c1c19c931f004626642d885a907ca0f8c46b83e90c5a126c0c1845087d316a42dd83e307d1235e4bf850b1315232e6eb80e51c4d2306199814506151e7e1da85b10032082c184c333028a0c22318c5b7267a1634318401f91821e7c465801f07220cf4011873f2795007e15f83910022007c7ec85732556033c23d87198e321c22465c02310662662460c3b3067a008c4cc91e7106522d64d48729137104969198124916706042824871804621c44cc4309861218f2458c73f07a922be22988ab875e19cc06c9222908b0dcc42248a7920a26e4363898a9133155c25080ff109d225674e82151dad223e1998fbe8c6f0e3431b488583a2378a43ac38f1f7921c60df8884908b000413645f98bf226ca413c34b250d1e16000837306ce09b22dbc5b70b6219e401189990dd216344138785106706e44534827804612623fbc3b70e723fca3e4c7d9102d18c67c986308f3f0f0c2c6801f26a51e162b88fa48cd30cb41e941a5873e069231bc32d230518c62d885bb0db61b5c308c3c3259117963a380508bc30dfc7d543e989aa1aec1f183e90ad61342182c29b065a0ec418244618af6498a16ac4610972065a0ecc70f01c740cc2ca40cd8ee64c42011c6370f9207642db85a90cba038c00882d5003e03340118497089e0f9e6d580e71be5038e0118497089e076416a85850dd21794008801f019a038c8b085b10b520f9400c85bb07c6007c06f931301aa412413b828b1ae637ac6f68def1bca00bc0bb8fc51bd2443417d820f0db6136c83340e380320f8c00f80e701c635d406f8db31b4611844ad8611247a1e1216ac56705a907664d481d907ce1e7c4dd43e783b21c8c4d941d98b6e16c433c80230c2a17843e481d9127625cc4dd895b089e1604336863107ce330c2f246319bbe0f9e072868d24721f6c41941d98b6e16a43e4865d0b6219e401186150bc20f9c498894112ee113c32481d90bca3c520ecc64907ca0f8c0008cc11ad2354c6a38d0300b619a420985d3265e1f2c1c28389203a07621f3c5b70b521f2432e85b10cf2008c2f083e70022007c2b385990c6219b47b08649125e113c6ef80cd01ce3832318c5670c2a257c457838b265d0f9e2c385b70b521f2432e85b10cf20f9c1f4859b0a9218c43fb895f0c92348a3fbc00106e619b46b4826d0f091f262d880230b521254315461192161cc44a743318b0613fa011c611004616dc2d483e500220f8c00f8451092a18dc32e89a90fee1f2448589270c92209c37482d50bca159c0668331111d209e48785b70b6219e4496866d1ec235a42f247c9892a1f2441383a9108a256c4b984530cda488c06b80d905ea0efc471484587520dfc0de81b7108a250444c8875250e4ab404a885511da22d43dd925c908b0dfc1d4866d281a3ea4431889510e21eec2c38f93255a02541e488fd11d20c5445948279376257c4bb837f0ab619242299287266a06dc42888d7115e1f6495190048f93125441382d50ace1f22413c6e906fe06dc16a85e50ace225493980d48fef1c8401184950c6e26a437085b70b521974008801f019a1fdc4858927111e192405a8df28fef1cc43e4c1b7115518de2b286e707ce0fa42c385488047008c31b80a08f3f1c8c4dc45f98bf226a23c2c785129e193c46547858c92192c4604637804618c41e7836d0bc918c61b385e4866302d4705402387ca008c00c801107c618442288631012e0cc42cf82270b0639bc39d93fd110a06cc45346318302167a160c2c11de1186e2c185008c2324e42f0c0190022109c3088099084e16c42d4862b0c360f8c31b85e1085210bc6a286310c22109c00c801101360cf43c2461b8c6e186c288879f1315186e3cf89870c3617823cfc6370f3e266428d88848f3f4c7c3184681876a47822f0c5e10d011d8e77a8e7704ae37b2340c76307c61a023c2c5e5014118c631889208ed30ecc832476387ca1da431b46a7a2e2401a318c6370d4e10bc31883e30bc23b92353c3e30c621a061f28ee08c6318c431b8429084e0f9468e86808c6318dc35386310ec610d421483e51de51a9e31b861107ca1a9c11a876308521da621a8ef28ec7) (ReplayFast.packedGroup 6 0x32ec57088dd117e1d041bb83c31656161c00781cd0042007424a9353052626bc4d2927312a122fe2d585b90cbe3c5445f84951655135e29e84d699772b840b14cb9914624740b1838f039207341368cb708f6503a58ec2d3163a0b5a65bc1cd039244540b14cb39ce232cc76582131bb132ce10f82151b3532be1cc86be92d3192c2a88f7c8507090c141437786ee25a2652c55124664982067c567001e00740d080cf20d9323e3ea882d0d152fae1e08bea92030efc4804c45a326012c26a4c3b8ade1c22104c1c9004a092c42791a5041130de21f914a8d831b040d64c258df6435a330c5b50cc11ec6250857d08a61ec230bc5e70c2d041607581048a67156c2298532982302a4235903698070e7c74b4bfd86661b623afc05702ca1d7c9704bd5858a46aa5e8c02f086e449a5b0c00d00120562570c5bd15c124c6285893084c7000413149398b1a24e2167c039059d2b4618b91d48b531ca42d442c3807e0b0a4a4cad112911b7e2b086de96bf1caca0641678732059a358c56f0d612bce2eb90ac91830dac460427b888a451a13cc27b04f12bbe9e2936485ff1b9c17f48e3a312238a573c89d27551ece2bf87b292430e5c4904ae38afa4e2a4dac389265926b62c68c02856f000415b49a1873a4f3a460c373118125062c48393076e0f8e39c894107c5032608c80c892ef129c26849658e6e25da0e7c1cd039e1ba41db837492031b9ca2748f187820dd246ecb5f1239220631681cb15e63abc10a8f0e90f72bbc0b1469d8c8a1d1c93845bd8b7a2b9c5e88ad110f60f0c34e487b95ce24745e88ad10b7a21ec0e083bf07760f0c95588f111ba24044d08379062641643db8f7711010ad61898299056924a62bd9234910325947c488dc8d3b1c84028869d135a246234ec7350e5224a22dec5bd110206f434e496d82fe2b8a2decbd1073e15942de87090c8a1a745b08bd515a20e8c4d289b524ce25b234ec69d0e7a24725f6c2c706851a765e893fd123916f62d585bd255a1a725f5c5850e392f465e88ae78dce2b9a5eac9b50e5626925e8c8a312392ee664e916f11912e063929218914706dc451487b837a21ea5b6c299194921ee0e0887a96cb09ec73f49ad8e5a26b25b0c7370e092d7e4d7873113492cae2d985ab0396003c00b81c901322b36315823a92d31ba41e18fb6834b15cc0d2495f959a25a44af8e4c92d30bac4b48e9c959b3b744b48e5691a326bc46889949297074474048cd8e461c420b1c3b502c61b9c1b383d50dd2233439f48d18e4a26d2466c16306ce0f5446685ab02c61b9c2dc8721000e197c2138d2306fa252a464c1cb0392348468082151a0922fe4a588d11192192445f416382c62b32582c44b09a92b3656688cc960707240e58af9803e26ae10789578b6616ac316494b929626ac32689569297193c325894a959b2b344d7864b13492bd66f28d730426378a579c1c91d092bc67398da104263a72566cfb7072216ac007801d019616e432f8acd1be52bbe0e681cf071e0dd2573c3b502c70e4c7db415d82ba05b40bb81631aed0d4e42888550f1a1eeca05835307912b961b381a095c7161c00b801d229a06b41df80de819f0e6c0674ae18b7216ac7b6839b0cba3272568c6e7073e3eda566c8a301662332565c8e122c12a5e35a91a285270a4c9f688e093ab0ed494949d3823e3dfa4e8c3bf05e926ee2be840f092126e61df897e9367175c7ee494192821c6a4c8c3910ace480c4c881a0935306bc9e288b493331b3c36585be9323167c4aa93249317161439d83b70e35261e2c3881092ff161c17a8011035925de2c285650e36250438e49738ace4a32133c02d042601647c6913884c7098c133837492d30b9c1718eac92bf395c1728e4692b7024404580248437171c02c821b23da2d424aac0a5008a00424a7c1af06c2068a4a4c5650b0e0e7c0d0920325aa0bd40d680a5002125063038fef0c7204c202fc5d30a4641ac02f493b80ea107a49cc6e907863e9a498c4a10aee13b2497c58322491b5636d8bb90da924b602484810816178c384401180223e12493c01122d924860088d988d5b0044356490f80224af2485c01126e1241600893e491ff004480448fd80222be2476c011267523a6008935e91c7004490f48e180224da246bc011251d2306008917e917300447cf48b580224c62453c01124a922560088f6882ab00440aa487180223ffa42bc0112001213e008907e90670044821470780221c1a098c011026116fe00885be804b004401247d7a02216b422d474b8e7e0142311c4a10c43155c427461d80861012291c02d00ae021a003cd2f000e23fa1ebc6ed0dce175432e422b8c0a08b49d440078456001c69043d180b610c48a9422b800e08ac68283d1196a08a4311809e87a31d2c3f687d7043e34b468f843b25c2207c82b884120163472115c00103de08ac11d87ed045632d410a8d1f08762b8a115c7ed042a17cc3eb822b0c42207c1eb90570dda0f4468e907920ea181c29143d78fda08ac0f7837306da1ba4692828f07ad08ae10a85f31a3e10bc21a8d1d1a3601bc1e8804325be3494691861d104240740198ccb08ee4ecc0c1822a8fdb000468047d780021724680462386da150456c422b8a7615143114007800e08ac31940078a820db400391b7035d001e37686e925d2001c374854106e6))) (q (q (ReplayFast.packedGroup 6 0x22364dc888983221b942a5859d126e26244d2857f0b3e275409989b10abe253243fc6e50afe25322fcc55508ca17e425e475f88761d7a437c2eb2191152e565854a8fc70f6c1ef855b24b249ba2a5c7e30b0603241ed83e107be152c43f86e510de22344848191016a11943e988050b022432437c87f0b061f8c2a588a5032206cc43780b50dca0f6c1f083df12ae16044ae486fa63e21ba43fc0c91152222444b887f1149222698f88889153223449581b30c2221aa44bc5830fc6152c81e81310cce26c44a983db07ba0f7c32484630fa625bc3ee888ba71a1232434c5650e7a166a2a5c54b0b360324434873d111a15744844869924e22a42ae89588fc7160c2b1859b134e2b2c39080c90fc61cec0ab931f10d222245468897036621ca444c889115921a644581b310d11f8e446890d036621ac30892c912560e8c3f14acb912a26e2546c3ad0fc526e6064891e90ff06cc98f887e929b0f841ee894c935f4ed431549ada2c247c44d6415f8ac6057a4d5c58321a525b60e6801d080213424a8c0070a91224e96584f28193224c4d389510b3a0f841ee83df0b0e24dc4a9896f12da26dc1e1916121ca184406b8133131215f457187e10e9e13cc27686c50a1a4c4c38f925712fa1c8433389b10a52233c0db80c9114926a620e841f0b46002420349a59312145444149a18a02183416d48b98736401405e81a1018622e24ccc405080600248d3499587b60f8493086a520c52646286898892d716044b14965a35a12f2403c6e507c20f7c403495188ba167424b48078afe201c90c459d934e25bc2ce896d12a21bbc4b5896492a312544a9859d12a226c24bfc5670736401446481a092a30dfc2ad873112a125b61d4872b0fc525ae0db859c92cb26c44db88a507862522449c1bd11051f8e92587e3112525461ed83df12a1257698f8872929b24143fa84ec928b1fac25e491b912a22b2450c8951149224e2c083dd07be19b4244459d892a25142ce89d507ba0f7c4958909121a246c37285810cda12243ef875110be224c2ae888d12920e8c37087212495224e3ea83db07be2414232819101623f64446459d87b60f741ef859d124a24ac484890d12ca246a2cec3e107ba0f7c2ce88a112b225744a688950dc616043368893091206442af91ee91430f6c1ee83df264a228406b855d016a11943e987dd091615f42c0898f263e22260d9888892cb156c324866d0b02118c8538488914322544b688ad0cda22822cec3db07be25c44ba893f12d61c8c32488950b3a225a4a2c49512ca247c4b7903d0cce12541ee83df12fe256444a93250dc6224c06b81910abe12343ef89050afa251498f81b310dd25fe81e866707b60f741ef897f0aba02d423287d30fba123406b932492ff40f4333896d87b60f741ef8895264a22a445080d70ab6192424690a708c525962c283db07ba0f7c2b2873702622424486891b07b20f0c06a89a1111a199c45e855d0c9a118c3e987dd1f0212324adc66d2445255e8e1846492ab0f841ee86c709e52546943864924b125061718ebc924f157c2ad88929013192497944bb89762022491c58b247524861c69070923b2a3448e872d8e661cb4656491d951a246648c8c2e84c3098415b49198e4a30c2485c469216640aa13ec3ab03e209f2482c3df07c21eba47fc8ff062e0c6c5cf48ff93f60c4c50847b18aca1c22291cbb7190a1a9465042e98b0e215c0d6405f8bfa174c017805f0a461d6c3ac8fed203a19fc82b91bd20aa075c87391f925ce4be42aa838104860a6417487b091fb11d45f848ed86f60f2238bc7170a9123a61cf8c7491c719143909270891f090c247400f876e0e4c2b7800e89d30bac2748ebc907f200441f48e19f8e492a1f1c2af07c52376349917c87c741cc0eb400f801e0f8a468c00f128123260078954917f003c4ad48bb801e266245cc00f137122de007897e916b003c4b248a7801e2b2a451c00f1351225600789908023003c0084881801e249a43dc00f12411ab600786ac8e8b003c3a24871801e242a17fc00f05fd215e00789049067003c47f4707801e23f22dfc00f11d916f600788e88b73003c47145b3801e23822d5c00f11710f2e00788b4839f003c44a4155801e05520e6c00f10e1072e00788568393003c4534163801e20ca098c00f0e0d04160078130804b003c2df401d801e009200bc06321d5003e082800f119222dc00b820f003a0d240e481cd266622dc00b800f041e00741a485b90b560e5c1ca83991146197c45d89191246192c0b141c9916e007400b800f041e0d1a0b1c00f039607247858e7d042a3a9a00bc1cb001e072457c8017003b003c10785b302c60e3c5dc801c802f005c48e401d803a0f2c43d4017801e083c0e581c9002e255c92640cf8a6a06b200bc5bd03060f1400e800f041e005c3a488a320da4bdc24a80ce803b16f446e80a1110223740b1838f001e32740e78cb7041e16cc2d581cb039200744a888d1117e060c90d847b2889254646e800f196e083c0e580170392041497e924c91bb2374440c00f041e16cc2d58880917f18b492648b79606003a082c9ab001d008625b80370209003e01081c1001d00860108cb886ef0ebc7ba402199762472007c995116e32e42c385670b6616ac0e581c9001e2adc4b681a1019e0d8456c84951599003e2de88b71972) (ReplayFast.packedGroup 6 0x21aa1eec9890a26144428581c11eda15c4392855107b60f741ef80c5017e145c43b886b10da21941c891570bf20fdc1c49091039614f4439922b11561a8c43386f5115a212403c8d3f1119145e05f80c5106625f415f8f670232241c1b093bd27e5118e1ed83e107be118c3ec885106a21bda25dc4bb0a2e1c3e7b383612591145e25d87250af604044be8517263e051c96492cf06c20e8c1df87f50ff201d406f80a5034614dc38790c68ff31c942bd85050e1f1b14387885b1ef249840e088e48feb4b3c0a381170f260a740c380a5117e24da3f1d26111e904462c584a30222048c3f192d702aa007420d89228fc7162c251856d035606bc4a7815506da44ba3e4c24306ed0d6632787e285cf3fa4464915682030404452835909e21fd44c481bf0f921544392857b038221ac34080d70b2a204c3ee82e710e51f26392857b263e4b241b08f67038215441ed83df122222844728793231202c43e489088feb04044c488a511221d544d847f3809a452c92d8c028fe31204601435982020d623f4d26d11051d562c58681076a3f6495484eb919206b21acc359131112f62bc881a86b326dc2788359123e4c7c25dc1bf1105124e9bd8fe886b303240e081bd130a184443e434f89560544087915085cf0f741ef85790915040645284f10fea12ec1738101255215dc1ed83e101f604642758943097a1fac40a85950e4207049fe890882031fd425d82e7255203ec08c8fd9016204044be42e790f20b9c1a784f10aee233c1ed83df038224241ac85951036205445e87d507364a7c23243598e421c9446c892b0d8a0354486866711510d3e27882e7254a0afc43c88cf06b2233c1a791570a6a0f741ef854b076a06bc09980d7259a24fa1a7d2a501620f6c1ee83df08ca1f4c3f9834f12610d662bb80b107b60f841ee83df128611943e987f309da0d3e099854a85cf21e446783db07be03ec08c81170926234c05888db0aee0b9c4a184650faa20543fc859485cf236c2bb8391119e1b8c1ed83e107ba12f444b87e90fd60d3c1ac87f3102a244c498859507b6233c1f084bd0fe21d5439091ff020223ec47382e72535236e06489790202251a249c1170232032446d897911e6245445087210e4e124c4d148db823203ec46788db0382244246dc57707b60f841ee84bd0fd21fac3f9881512261b142ca88d98e421ccc39293131255234e7f38535076a06b40bf91e690f303241ed83e107ba25644ce85770a9e236407d8119130212f408087e9016202dc3f988d309da0e6c09981c1034621e449248d98192267446c92a511bd2366064899d0a9e15dc1ed83e107ba0f7c05884650fa61fcc27681330382152c49248cf819215442ad894689d7032427589790aaa251a403c8330a9513ae2a6854f128512ee3fa84eb09760afc06483db07ba3d9c463911306c60d8405f810d1066007487281a900ea1d0c48e84771e7512ee278857109763db446388c3038224448ab8fe7021202fc4b0883321ca22b44c18807258e236225dc4f10aee236c2a885770ae20f6c1f083dd07be462446381c1097623948ab8fe701f602fc46788ea897715dc25d86a50d7a357a46dc98111b6237e0e0892491b7231c2a6857107b60f841ee83df22ae3f9c07d80bf12e2233e25e88330fd245543ee80d7091523369c781a8915b0efc2d981a89143155c4ca44bb8dc60f6c1f083df0aae1a9425d44eb89d61c8495344eb8fea0f6c1f08891057e4aa407d84f10aee25f42a684ea913720542ca489787b60f841ef854d12c922460648889132d222e05f887e9113070448f487f906643923fac7f511051f263e4859490f30ed406747c98f921192403c9810e4a260a3fcc72127f91fd60df84f0801f163400745f987220ed4451459d873e15cc49681a5009a45ec20585df1805156642b93068a970ed4067915689d712f489e85948927035433393130d8a03241f083dd07be259c2be84eb0ff21d449c6849289e303244cb40fda1ca3f6495488c922c103264a680fd10fe26e4064891a82030f6c1f083df0bf1032606488ad1371032607e887f100e03242ce894d0a1a24f44b9889081fb03242a5859d09e224cc4c884f110fe152c4c780fd019215641ed83e1128a1fd207ec9b90192152c07e810110f24a8447747f589e2152c4dc887f131e40f433387df12c60f741ef888a89e3167449b80c90a1a21fc4dc80c907ba0f7c992859f01ae04cc966897513724c9406b80c907ba0f7c2cf8133259a15641ed83e113161b1427887f50fd612f407e810110e64a84475487f93720324444889703221564450850d113621fa450c57f0dca24143fa89b9019216742cf813310fe255428788f9246221b244dc1330b3d22262a588891596226a444c6e5100e26e4064854b07ba0f7c0c88559111224143ef89630916122406b86670ce6236c1d98c39243922262a5896a900f152c4c48acb114a22842bf86e513721cf439080c903221564403888d120a240c424885b1362269c44488cd101e237c44788ce914322844dc494d8a962622446c3e107be1b942bf88048193032448f888d12fa26dc493c73b0ac24a32456c98b0d8a40f4333896f11530f841ee83df0afa122496584ea91431cec4db488d911a225e45089b8911b22344dc854b0b3e48c4099897d1312240c7c3857f12aa1c843a7885d2431)) (q (ReplayFast.packedGroup 6 0x3f6407e88870d9a02f460d81bd0f3e19f43f8859b110e03f495485870aca1b9c39086fb111a2134084845b209a152493684ac911b285c44689ee8fe31b643828c030e42191478b87f10d1620ac7bb8c9916be31b2443c3bf1291145e28b828c90cb030c00e469b8d3603d425646598cb2195401245798af203642db4827983e315c5e447f1992a489c5f347e383722ac23e9c3bf048a0e6c38186c1115a16cc41993c9035d1b0609f81090d811a3e9fb92fa86b30d6464b46198ac6165c24a895086b3324c43287e306b218643e985630b3e161c24a92010fe24c9406d8833027e20441d9868f12da0734200888902be150c2528fbb1ffa505c241803d02dd1a3e3f1861906b221943e98495118a158c94888270b3e48043f883b31f7622ac35e8f971df23c744288b3b06fa20bc3258f05085e1a3a3f8c587092a167c99280db10660ecc1c782451f7e21d40638ad90c6609ac0af804f02dd1f4e46281930fe2209c3e980d10cc623340c988a5112e37ca3e9cc9310ca1f8c1ac8619071e09141c38875119e167c7df817f0766161c56c87f1264a036c4198497110e1f4a467d20928251f4e64c88ab0d7a36bc0738c550fa631b23f8c619118a064c3f1886506b21cec950923d1f0e235230cc7e3118a21941ac88cf104e18643f888270f3e3e8c59d461990ca1f8c1ac88d3119e1254918932510ea32646498b7f0cde18cc9328be915ee30fc0f886190cfa3b3246ac0d1114a22ac35e8df691a7324c3f1835910ca233c413932501ae326462a887716fd23163f188c506b1233e1da8587207a509c4c548c5912a2ac21accc1b036e0d62444c40109a90d6660d88650fc60d644448587077e06bc0d680db118a20ca466cb3918a64cd463548c5918e2ac2444cc55111231b499a8ab111162cea461c38b0abe19249b6928691630d849bd435986b2168660d81b715610d661ac88b10b4230643918c1e91630d643a0867d0f3e3c621acc3591112306a1acc8650fc6230c2c292ad078643949e2813f11620f741ac906d0d7a22ac0be8df701ce36ba461c5850ace4f7c3b847e3992206e43f18ab0915722ac5d947e390ca22f41e287e31152126245ecc910382306a381c39b0e051f8e60d87e31921212e40790bb10951f8e0dc8ab128a60ed443287e30e7e3fd23f1c3b50b1a43949e2813f0fc622e61ee8fe8916b16d415147e38fc622c65bf8c55253a2cea403c0bd100d22ae3528c82915315c47f488c722ae02fc08488331159229e1da91e6914b229405b80b514c1229659380b3153119ee49a85b58b5e16d433d933c91431c843978050912f19243258b269123045406192a490cb2194516488d945e22bc50d488b8ace22e23abd2130ead15b62b6840891131cc464945a18e4e1cc464a40c981921682443c3fb09a921960de886490e70364338887290fb1c8c8584865945a219443e488387660e3c12291011f7d21f60d98ab090f3192423346f98aae1a9437c434b8cda1604229923912b61f7c1a5945490ef19bc439c6491f521a2c1a6834b1f0521b612189b4904f324c3918c988fa719242ad872324d61f4c3ec8f7710a2209c925486b8baa26ba433c3970d9921963fa88951835206e33880d90a5120162d986f285db0a6417647f58fea32421c4c38912d10f2e06e83ca8ff33fa440c9091017e215c45646d5a6ae1b523fac1bf14591fce2bc8c6e8fe32ce45be8c95258e31aa3f4c3b311611f8e3978c9287cb0f0c373839307ca1ce49908653220e4c4a3aad265040a01dc8aa46f7877e27440d6813f0b651b362b3920303420114340c3bb05d2029417a45aba55223247ec459da7861e4c05288328b2719cc9164591873a22d22b6c00d0959145e07985168a371ce41ec4519a55204247ec92d5115a02fc419451780ee0562278c4a5282d13ae30684ea8807178c20140c9819206e427844eb9ff21094260c075227d12ee1258856877b0cb483d4101877a1b3438f40c9819204044cb44b78e9201421fbc3b50b1613ac3404351918e02fc1ee8833119904462c5815503610406452810102220fdc0808351022212dc3aa8888896f260428c850b110e263498f88de88cb18041ed862c88c711dc2ce43e1873e1fcc96187f103490f7e0a58fd907bb02fc062801c87b7175c2ea8c0286b343948b081432226231c45390a082230d444d8810106a20d6493688830a3624dc08892a886b326c44c485130fd10d46080835111120d642b691571106146c2898937022226221acc8830a3225f21a8c1c102020f741a884bb057e444c1ac8909118e222a1acc1c112550d461a8859306b20f6c1ef89b70dee012405e887e87bf230c46a850b0c2223121edd003057e070445e43518b22164c260855106b21b8c1ed83e107be118c05884650fa61f6440283510dea1a8c7f889b707b6145c08b8fa119b614d425b88c3017a0f0c2d593528a2f1f8c4be44638b22164c260855108c619243c987e3222625ea260c55106b20f6c1ef88510fb2119405891130f26145c4c188f70982235237bd1130a2d13061cd927b0981145e1e192c907ed13061ed83e10d4a498483084c089770fdc30889b687bb040425d83dc87ef2624285897c87bb26241ee83f70a161c9428b81c11222242480183591179145e15f897c87ef144c44143dd9312142c28981c107ba3fa48a789110232) (ReplayFast.packedGroup 6 0x2e436584fd243a23142df838d0142024c24b40b98b060ed493f859f02a24c9406b8895207a262c36780b9076a0a5431c81570491102e44a827d07a649fc0ab859f264a160c52189cd147628ac81e898b016a1b3c36584fd092e102c90e88c50b7e0e34050809381260d12205c15102ae0ed49bd8b93052a43d482585a50d72102c25c8249871e1d5c12444b9924224c470484b91c050f4e390873b139e28f451288c3148509f62c18868817327cc4f280b910da090c1c692830f120f4c4eb878f065a09f4500455d943228e42ae89d5124e225451f872306971f641a54927924e29024a1cfcb070524c633180d11bc1157651c89d5112a0d6451f86e30ab6192451489cb144202d425081910ab91f664618a208f6b1b1c500463f8e4628fa05cc9e5139628a405c89fa88cf119c50c455d88a615f48e24467942228cc233855d1472257452081b71396222c4b3455d9466119c8b090e512fe4222299c63f2679123e2be92ba86ff0dfc29987b5250d119e5198a391422286423389e50e620dfc94388510fb219242ad80b724d62882233ca39143228fc49889dd0c9a02dc92b8a1308ce123c4f54467910e274450389c301ae114c2c0866d0aba2ca423349319262221c844493192de256449889e912d22762498c96f12b2193433e893112c603444a189611be925be39b83d9211124c67ec80b106f6258c93a878b105a24c4510496b8bca03f425b44d38ac2134a4b2c319140110764b2841c891f123c5034969915e277a4b3c9f3115e28824b2c93b0c12402c148496393d627d493489ec92c319c43378a2492bb28444acc72b1481250e05b80b513790d2e99280d70696271248dca3f14221cc451c48ff91fe0dbc48d45d18736239a1f1c5d107c519a61c686688f5f250c560472f95721cbc55f46e58e4250fa273c58d07864dd48b041a594c64ed40d244bb89764cca1aac6e508a619b47e0924b0912139c1aa87ae92ab315c5e649538d8e117a4a7d2d521464aa23f9c5770fe525361d6895a87fb07044ee409387fa024c3148450926f163c63b47258e4a24da4a4cbbf24de2c4247dc58f11f63f0c39a8ca886471a9c19190c0871319c41c44947837e27ca4a2c3ad1769250e3948ab8927f06e44e0493d8c9a2aea49bcca90e5e32b2392c7290e4a329a49ac0b7016a299a468c57311a12486324864d13cd22265518a6d0ce62af243cc6a309a5186639086188b270ebc2c948778e4621da1c4c72f071114ce2ad887889d3139427442c98dc614ca15dc2c905750f7e08e8888877705041ef43b187622482174c3bb05d122662ea8fd28a1f143c44c49298e5224a2399c733267d121603492fc859f173c16742798dca09e21a9c37b06a5117e285848485ab117c16a4293877e0a4a3d4c21d0f510c9e21a832685ff0e7c17f4933979e49bc58a49318ce21934345492b86f6416222cc0e31f11093e3378c0a83db116412741a5a7f218b2023c1ed0096011c0d2421b8872086a27fc60309fd225e49a8896827b0e3c09e471b87b618aa124c71b04921c72492cc79171219cc65446d78dae141248fc4190c591d5e33e86e9076a0e3c1e9937b0ead246e2ee82d8852b19f497d829492330cf411e426d848a0e3c136420184021da248ac5d5283d106620c86010a0918ee056863a8c6b169c31a4913a70e48aa36bc4a90dad2446251890d12120262486c043007e1342484c06b00de48ea477c8fd239611dc137426d9fc623bc1364271a84a09c2281ced51dfe0864751424786ea091c49a8502920f3abc78782151d0924160c7917b08a1240e15e83749203168c8bc48ffa41609ba123c545288e0dd2057c247015d1cce47f87350e66329a396c72d123123fe614872f185d23ee6188729185115ae2b58a9691f3128c27f807921a523de30185048d5b15bc356430b8da60c2a47ac54d155923ce0a3858b1342431a478c245120123be023908091d70fec22848e78dd2091447842498d961ba447282a3049222ea472c5a30b4e1694151904e8cab19548e88c028c7f18fc46fc0ad08b50c8619088ff17990c8647f8a0106422e5246dcb9f185e1a94609420b854616bc10548d98a6e46a246ac5a30c02102c22848d3a332114215dc0010575233e606867316b122960a588a490cb02f443248cd829614040378186909f0dac9e2884e918b162c1df81af035a05442d948bd9f6a4ed48b748a58282007244bc84f06e9223600e88bf256521363528a288a7316a47c48a1e815f02f405785390ee1209e18b8b6c8feb22bc5cc479f8f3e1fc62c79452850319cc1408f888f3f421c98f90948cc30d641be873d19220e743f140a7a3ea029c077c37501de47dc60186518b4e19822d0c015001204b228dc03f0ca10e761ac837d112a0e7428d85190931146e1be889506b215cc7f3851b017e126228dc3590ae60df496a839d1f42168428d83b50cfa1e7c1c986c1106600748aa807500e601a40ad92450da23c0c73f8ea91b5a3bdc016821320cd16861be889528a50e761be88950fe90df62d083591fb20e7405f88bd110e0e7c36680fd0db24b54954879f0cfa3c5c41381bd145a49b40848833092a0f841ee914d1dd201a403a8dad1dee4a9c216837c873b0d6445e839d110e0e7c36680fd255223a43cf867d229a387498380e51b590e762d08359117a0e742c385651eda))))) (q (q (q (ReplayFast.packedGroup 6 0x4462858ca4812f025c1874023865a008c8ee89c726620a9408b85b90fb204442c680dd258a0df40e081bf1426281c4ff8953141106163268c8f24d5052644f824f1415046e0dc81c1151503e6898903108a1008e1528117065a163c01183c101f20e5c955874925920a248b040f98782163c964916111024de407c8c090516046c3a4938101aa4d5482d86f30082241a08dd16126f2163c07c828b1812220408d90e507824b240ef837d0b1a1ba41cc814915b206146108511150e126484183ad276e21ea0c2c39921ca077c2c686e90b1e0b148c981e3276e21ec0b78a8682930a2c2c683c1051e0692085c69503f903e68b08881011e0cec1af40238b1e008c8c4849880470efc96484bb1f260a6c9688023065e05240a2853d01b6433c987810b04060a1c07c8185223a0a4c02082d689770cb436a83bf25920df42c787470db212ec78f46d58372070454944bb8e5a06ec12f432d854a4f5c08b838d065a16348b090e51022036c84a86cf0b7221c40ce8f7115cd0cb644893d7071a1b3c1ce82a5022e4cc42c784bb0e7e0cb40df86d489774cc41c686cf14ee0e741528117233a500c37392a925aa043c45685b309761b640df81ff119522469eb90948cd306e45608aa512a62a12196c3b3065a224433448b583b22ac2450cb3b0a162cca448d07b0e851ace03893ee851f0e6406d9347077e0a2c9f5890f051e010435982d690f7114424c856f26ce30ec234900c858b0b14622435f81b603741af486d83fe28b23fac5510a9a28aa3f9d1172752183c28243ad8b4616941d647efa6aa197a3ecc5710cca21ea3dac57b0fe51ebe807912c8e530efc9f181a88de736cca328f0e8daf0a4414685ff11811b5626d86d903fe29dc7af41ff8f6a290204bc6c508bd01b6036809680fb07fc046807c8c4f189c314802485130efc14480d4869f3fdc1a7829085134c4c14486770da90dbe2b9900d18050a7e5b090e4851f0dbc14f85bf051d145e1b7851685170a2c9ca935a8c131b5c280434f851a3f3c7e686091181077e03c83b082230efc1a781df0b661bcc08846cb8aee038c9d24493919206321afc10b031d045e0e0811706be2d3c9eb8b5886bf045c4a342519ef225245d34117822e09440e0835f0e4251045cf435f84a2124c08b81c106be2e7c33dc38f07134de4872813f078616349e291610dd2139c5c98375112e22d21afc1170fb6124c12881c1022e1e7c1af839d2006163c47183888ca71b1c5ca43899eda400c5e0899b0d9615dc22c8bac815f2244057883322a90d7e5d187d91eda1fd45cb42518926045c0e082510ca60e241af46538e4207042c793fd173a1ca44508ba301fa2e82128c493022e07043f7825107131f641f287af0372194c52c42518fde16341e186e90926045c0e080fd1f26439409f8389072209441ba867b05450e265868b9d17420e245cc469f8d3e0a8a3f7c7ef022e21b408b8493263e163c15f839d27fa1cfc471d2a91fb21b2c98f83b500f62ff40bf93bb22aa01d4160486d8372296453f92c714e91fbe08b81c117462c349638b988927124c08b87db837229ea3ecc1b914e5194e53e838914e9124e329858d07864774249811703822e7a329c1170fb21fc432947d9822e1f645e0872917791f6608b81bf13fa276c96389f88f8b428c2d093ba8f6706fc4fb435f8f5e1ca41af47af837229e22acc5590d1f4ebc8aa4653837e24fa1d8c4eb22ce4cf2128d1610b1a0f0c12886531eca4cf208bc11707621a3c1e18fba8f5b2ae45528a6707122afa347c1c1022e0ec42c683c326fe4212289c9c5137a27241c489cc852b16341e186e901aa4c4c14a868e8763144c08b9095071a16341e186e922c21b3c87293c509ce512c1d881588a27045c2c683c3138e4f142de91dc849f144c50841b58ce6093a08bc1b5038206e408b472d8d8a008c4aa4117a7ae045a295c7ef0fb614ac2ca41d98a162ab208bc58f022e24749558a90822f2a446188117265214d47c992ab231229441cb8f670af60ebc396879f132625540ec472d822e4ca429a8f93255646241cb8f670f2615ec52883ab259e0df44c9872d0b291e3e9638a888e5b204c40a8f771ef248644998bc484bf1b1c54241b5836a1e3c12f872127fa1eba12fc1b50f1e1cb41cc825e8e5b06d4396878e8f4719c4607478f837e29044e587570f1328844578a188eaf3db451092c713c91b3e8ee83f78ae2455c1fb81a284bf097c8ee41b5832606d484946cb8a162ec214ad02508aa0a52356c7c518fd097e390825f11f5154e2a988f487572e4c84f435f837229fa159c29907560d7c3d1425585320e043dc82550f2e0aca32bc56912d9095637187b70f721eb47bc82548c7f43d42d18fd68abb0d8c07c4515809a101a1e9c3d3192113f65b090be8973168c7e6935c84ff0e04121827e88cf42dc11f440b970e2fcc0f88afe87cb0f948b043d38a2a31021d6c6570d59011e1cf857324ee011a1a5c8f3259d09fe33987b284bb090c3cd87970f1a1ee412e88e3125509e613c827e84fb0ea457642498cde3c62085c10b0236007205cc5731f4249b493891e90e09024e519846714321574049827d017209243918a3884931574049827d112a02e41a58a3881734c9406b8157144628ec5018453075a18fc4ad4093912a09f41e981570b3e102c520903d1316) (q (ReplayFast.packedGroup 6 0x7649c3410d801e00342c683c3028a008c2c78139021a45820a2d11304b24dea09cc20302720034147800f0b1e4e042758749052a3bf4784814509c63962101c02302720034007858f270213ac1d083c30b1a1ba48728143027e07840fe90ef06ea150c12581cd1066100426a8af327e247640ecc03d16dd058e0a2941a82730034872800d03b213ac00780230b1e05140f093f726aa058c2b483c30b1a1ba49b593530e8a181c09c80d482c704fc0a183c30b1a1ba42c78881023a10040fe84d50a8612940b185bf276a035437d91d9007a23ac24d41d9801a003c011858f03b107f62b4854908ae195a0ecd313267a0f0c2c690e526f204fc0ec935323c60a8c09c41d9a67a220433b8675023a058c128400d801e00340ec82bf263e1f8a0ecc00f001a0df438781b903821b740ec410d83fa0434251858b028e1404479807501be4fa422b80a51ffa47620fec4a30b16051c28083bf208e23cc03a80db04b90436251858b028e1404869860d0dce409422a816327d248ac479846d208a0d8461d400da3ba003c0068f67222604641b18361021a0d42006c1b9049e0ed4006858f03fa2a12006c1b9001904e622b86e7035e4dec055905f23b10036007858f001a093c1da8139040645540d680dd01b614f424d825d839a4fca101c00d049e0ed409c82030b1e003c09f825d0b6606bc29e829327e605fc03d42938b1e126a12ec13f0286008c7fe83b50b1e003c26d811d080209740d78ffb094a4e1c35d9417007a126c2d1912d08a1097600582928407093c2c7800f040609748aa4203849e0ed42c7800f027e080c2d981af0a7a01ec0bf884684070f7c007400d85ba003c011858f0dce080c12783b5072600349b583d50df6476460a93bb027e0a5c34c8c1d10650a5e1da800b052e4d4a006c203049e0e4c1da800f0b1e0a6c8aa81ad01ba036c29e853f0cae003406591d90df645ca14dc023049e29ec14c83b50b1e04cc03d831110862b0214bc13f02860a4e29e86568407003c2b480230406093c1da8393035a1c2429e82968407080c37382dd0ad2093c1da83930e120a4c419829b0a7a50a474881ae853715a414bc475099d0a4e2b4800b023a100426b93528407163c1df82030352097606e80db039a09469a0849a84070efc37382dd028604fc127839325320f7c2d9883304960dd4105829682731eb45374125862a04e2071c3790249003e00780e30b1e1264872813f078616349e2861101fa1ba42b8825926d60f742a48fe7250a4e02071c0e304a2080c12e8293058a0a6c63242c581c6080c128825d16122d9c5bc933516d50a4e6468b3518a24a745bd425d84a2003c95488e904ba45540bf88a684bb003c071820304a223a495480fb25a2045c7ec80b119160a4c14d8b2d17ba0974603429b915e4b1c592429383822d5a128c0e318ca0a4c2bd800f118e080c07182511fd24c7c05f8833053509460e082508537455406b8b771f1219cc9638861114214aa149c0e3191509465ab92c71635080e071800f04b2080c5998c4d266a3192101c0e3001e008c64480ef84b203ba071c00f0406094414d80e305260e72071c1170a1615ec2a68ca501c62e3214dc00f058a23a4967839d25a20944101850b0af615342ca88131eee486414d8b5484a30b14101800f0dba0e7419682510382142c2bd854d0b2a32944098f77243230bc184845f18f90c261df86c506122fda128c50b0af61534011859504a22052196c00f058a008c07742c58406003c12c82c505274c7c14942c5858a003c12c81170ae2080c1ce850b09420a4c8ab80fb0c422e34250850b0c4215ec2a680e28527070414942c5801e096410182c5073a4c7c149800f04060b141ce92c907464b3c4638fd9017e20cc954810907ba096408b837900ea519c28283110d8a3e2c23042c5a55203ec12c84a10a1615ec2a68595102a205c3f5882f097e1a8c6018645058a11644948c78858b2e245b8866d0d150a4e6068b59258e2c7a12cc8c704b204fc402883284b30efc45681ad02121b0429e855c8407003c10181c104b24c7c96786dd180a2c845ae88e9253a30ca12cc1c10406003c1ce85770a16096408b82930a9a0b142ca8ca51026318464087dd0af232aa149c00f040607041ce8fd901624aa407d8259022e142c2bb854d0525096628585770a9a008c2ca8813102a1e2c077832d194a30cc5a58c6119020e4494c8381016e114c58381d104b20d6c1ae848e865b008c5898baf175212f45e140ef877e1b9c95485730e0e0e7c8fa824b01dd080e0e08203263e30c2101c1c1001e15c4011839d0f6a309c25083ad022e12ec196915701f6080a25dc023075a045c2a692a91fb203ec0588293913612843c587eb097e2d245c786a30702090c14943ad915214645d1832d994a30ca162cca517210a6e22c8be284bb090c1bc831304ba24ac15a87b90d461e2c149d39b18050a3e1be83e506b107660ec8a9284bf0c4c54241d994b61e3c534400f801e4772092c31304f9046e12f8ac0801f154c0dc828f0c22003c554811b0aee0f9455781d914be0494555400f851e184445a8611001e0d642bb802314f6329455f400f801e093a147caad049e4c7c558824f0cd20ed42c781fc85130704539424f83822a42101c621195907f6199807a81c7038c0f1cf890e2231ea0d2c50b0c45) (ReplayFast.packedGroup 6 0x4b0411181b90e961d1c1cf92a90d821c3433e9453252e1b6409c80a71172050c03c8e651eaa138c7ad4087884e021a053cfd9073e15cc05341b9801a03f465041a98e421b820d2c6ef096d06160068b84827300349fd41258aaa49aa088c7370221046e3908376822f003461141119fb249b438292710bba15cc2c292d323a21afc17f904d182216ea06cc00d00a102be92187390171025e0068ca08047328c006c1c10372003484a8023012e036405740dd80ee1da206cc6ef072204e42c787e8815f06fc0068a10812f00340df89f30536025c3ab8226812f089c4f9829b0f110036011829b001a025c05783b510ea03641c38fbf048a223c188872901b603741448a7b05361bbc006879f06b204e408d8551070a2a9422f8a85155a2e0414c8843039a216c0998f79035a1bd429e853510f1036604b829b001a008c0578875071e1bbc3cf8359022e0a2431e813914de2a1406c87a51701036608d8a8503ca2952057c0970536008c377800d0f3e0d6409c90030e063db41008875022e02bc07d81a5252e03645b38ae918a22f5c62586730249036614d813918ca322c4578b76815f201c952409780462a4414d800d0fa60a6c0068f6d20061bbc3cf8359012e045c1788111180e22bc5ff40978272305c0888116804706ec0118abf012e06fc51f40978af60a6c00690031eda1e7c4cd839d012e0d6c05780d701b2142c2ca8813030a3ddc0f18b8a830b0a6c2bd85950d962dcc1aa8b6881b304e414d835118cd025e14d800d0f3e0e747b69003133630ac32182010d962d6a011c1bf0376025c01190930536163c006887501b209141c3865b0931036614d800d10ea045c0c28faf0d462ae42bd829b14de295455283af0b5219bc06c82510502216c1bb821504321e5c1a6927c830b0a6c0a4ca9d14de22bc5524023812e06ec1d68149058a3f648ee80bf07661fc496a92a90726163c01190910d62072c1d085b3115a01e4983807709364d2423b8c030d561b5c2284023858a0e741d9829b0046011c95483930dce06fc09c894f28ae168453b9155202e0a1c0c294370db207fc7834185837e4f0461089d682930a6c3f8802325aa4aa47ec81bf23ba02fc162855905da072c03c89f3037e0a6c0a48a1f258e278a0a4c1bf053614e442f882f2552163c33789290d1a191430a8c03099a2dba03cc07500f2455204bc1bb152206fc2bd829b1fb24b541d68a0f012e0e748ee879f0b16231405f83fd13d6055433782430356035c1bb4097837e0eb45078fd901620e7c96a92a90dce04e414d858f09b6052401183fd077227ac503866d030a281405f8343140e0efc14d8857115a06a484882a1202e28241438096830b0a6c2a78184877306fc1d68a0f0272163c34e89288293136c1cf92d525523f6437381bf1eda28142a7814913d60efc12288f1202e21942d988ad258a145a0a4c4db0536052436543ad8536163ca29800c84030a6c3e9800c837704e456081bf027247740dd8a4081831e1406040c7957219b455240c1877209141c78fe306ea031c06082a10b66080400e43a187221fe21aac813102a3ddc3ee835486b70a6c0068139126d0bc65ad811116ad0bb61da857107223fa48ab88190f890a2609c8ac0844f290409cc2890536008c37483c30272045c9c2822722c216cc9e190868513070414d8139044e0a243f8800d0f650a260dc8288822315dc14d8110853f0d9489d41bb85363db4006413985e203f40df829f02721fc411381ba82730bb41c2829f054a089c17881c107363d9c14d879f06fa15dc2a8899311b604e2178c227210d0bb611381c1185d0a7e0e0822705360034508422785da0edc374835b0f3e163411383bd070e4e149ec829f0b65089e1ad879f044e0bb41c788e70b1a0edc87293c51f7e0bc43e987da844f0bb41db86e9054a16343fb90e522c24f141ad838f0f3e3efc473888303be078407982f1267a16cc472822710ea1f4c33a93b70742197413643a18b1e031c7f1936709350d6e0df835b05ce47721adc29b001a424a173d1610ae20b9c87242ed8fee06fc17687f12126045c152867b05d9058e9bc90e5027e16349e291610dd2139c5c98375112e16d40b142ed853600342c6811705da0b142fc839d0fea29dc2bb83a1070a0d6a1d0c29b001a28fa176c29b001a06e41d0429b8b1e0bb414d83ad0e421c4a1d6c2ed0e490e8e0598884862b046c55842ed8e42163c176873307b206e455c873515210bb639093fd0fee06e439741e5862a0bb20cfd0c303ca067a1d0c513137d0c261848c308703107c900807503510dfe41981aa86c714c4244435d927212b20ddc1bb13950d6e426813886871d1c1a1832103fe3cc20ddc1bb142106d60da87a286a33234627859316f1049614c812484931cac124432d8e620dfa184c4db12a904361bc810c85170a2c93242c587221b3a151c91726ed0a6e47d93d0852f0e441fb4295822e2d3207bc0f70d3d0a4e1e088bc80bf10b402f428f88e6242a12ec60d11a9094633688e0849f00dc1f14203894a1aea0ecc493031d05169698c02827348cc37a411d83a23a6a086c3a522bd003e5d6926118c900368ee800d021a439409f858d07864f148b0937907ca4c7c00781450dd2008c2c781df03fa150c08e8881215e476431f933d1eca1fba08ec4a5023a100426a94171ffa))) (q (q (ReplayFast.packedGroup 6 0x118c228411da5a61c6a08cc47723b5045638d8fd311ed044604a891e814f0034620407d80be014498f839c80bf0e6c028839d00be160c2b381c91ece3db438181a102960454122807d00ea01a4a3385050a02151425482f323ee1744304825d092d01f608a824500be01441ce85830ace166c39081c90e063db41cd80a700fa001c028839d029600543a08b630222091a03ec14b002a004c2c1859b020e106c44687410da601f41a041158736017c053856700a20e742c1859b07121d02088c6d3020e125a053c051073a017c0e4839b0ace1c0c7b68f67200a160c49686550dce004c028839d092e116c083841b0116097422883db0e89017e00685e500a218441ce405180a2017c1c380a6821b00345f740a780a24ab40dc405180a22254053825900bd029e0288567014e04343a0931c821b046402840a7814e0144086811112e61c84092805f1102045483680b1023904965d08b9717324cd4586411d977e2e9c5de8bad08a60cb2086c0511116017a071c5870ded029e05381a900a102be057820118521c8c61840af994e32b43958c2e814f014444a8051015e029c37787410dc1029e05780a700a2043408c8bf701c632b208cc88700bd0436028805f110e30ba057c0af00a2444c80181190222017c26d825913a2261c4408497026e0ec402488eb09aa13c481440af80a20444053805f015e04740868be506261f4c12c8b3303863132086d26110aa1eec3e98259021a2c645ed933517c5047602880a7022202bc02f87d304b22c7c6009335181902be02f8c2f06f22fdc6448ca706260e941e487b90faa1f4c12c8b4718ba31f405b864d0249029e9188051801a2edc00680510dde069415f86bd0a46017c1c8929904aa1b440dd894b0491014612a822700be06941d980af04b2003402882230e7e029c95440af84aa017c0d28391253202bc04b8739254d02be00683910da20afc0578afd1682198c62c85230d7a047212ac7d300bd09260068afa844f4a5c0d241ff870a0f242f0852d04a9070e32780b706a649ba0ddc00d167d069600681a5037507063a480d88377003402f87d301de328202fc05f03824ab45a781c1112a136c0e0923100be06ec36c92ad03860e9c5e08b950afe194c5de872b0cde1c4442f88630f221eec0ff8b1104860dec141892b1a5209e20ffd2ad1eda2e9c4578bac83971cc45de41c383824ab402f8b9e8383017c0e081bf876a06fa0e0c4db00be070c0e586d902720704377891d0e863c7a0e5d16121ca072c8c487930b3a0eaa0e5c00d00be2eda0e0c00d00be07020e1c00d1f2614d47d08bb683834e6403c41bf9f7601e60068bb680bf017c0df8079038204645bb405f80be06fc03c923109b606ec0d4926110922e3c9df8b54837f07fc0df84db00be01e40dd92310396070408c81c283971c847c381ca83ff06fc26d805f00f206ec44a81ff04031cc43938ca883ff12bc15286ef0d7a1a943a08f1c837f136c02f8079037648c444a81bf0dde0a9436c830903fe070408c86bd11b6305c5e38b1b180e35bc13f41ff80f248c444a84db00be06ec18486d90dde0a9425786a503f71af478d41e5a29a06b40f1c36126b107062b3858720da22c40d041bf89b6017c03c81bb112a48c42c386ef054a056c7b681c920061c0c009814306fe035c03a81c1037e070c0e5c7271915070e5f280e3191506fe2ab86a50ace070c3938c7f17f2317c22981be83871d345fc8bdb115e2f8a0e0c4db0db21af446d83091cce3d5c2718f5c80f3003403c8b84837f12842be839b034206fc07d82b50f2a1e743ee87a10fca122c0fd84e3097d06fe006839b0ee2068405880fb056a1e543cd879d0fba1d943f2848b01d20f4425f4079801a017c377874b001a017c1c286ef0dc60a949bc805103721c841738391057e1af429180790712316433190531ad62124a2c921680f30034028872117ea2f644398be080bf017c5c68079112a48c402f80fd16b20de45c78b5517120c4c395827c80bf01e40df805f038222543a0867d195a092465341c1a462136c36c8587054a4aa49368fd925aa04240e08f6d092a0f7405f804707c2050c1bf807300ea01a40a2895f046e18cc0b78bd2828b3f64954810907ba4b542c380bf06fe01a40398f6d008e1254936889524620d0411d871b08f605120e0d2a902123f64936839f0dce159c2c384db038223a48fa914d015215241b7865109590706954810925aa3f64936839f0dce0e9c2b392310b0e0a9426d81c90caa02f40a1867d08b60dfc2a4807300ea12b434b87b10e0a191439081c101c62fd49338be283830e9c26d86d917f20a64189810d0f6e0b043d081c105de138c77d41c18d5a13a472a405f80f248c444a81bf0612136c36c8587054a056c61792a924da3f6496a81c1021202fc7b6849507ba20cc1bf804707c2395c039807500d23a0c7768d291a563ab477d8db10426017a0e0d23109b61b6444a830925520704474914d1c3e05f40728db08383003495481091fb249b41cf8567125a4b54373819302b648c426d86d9112a0c240e18775203a161c15282530392195405e845b06fe15240398069095a1a5c3d882691d5a3bb46d88e83042641520dfc07909b606ee872813f0786458437485670b0e4dec9a99113015a152494285b5095906e6006896a80f3003415284db00a2) (ReplayFast.packedGroup 6 0x23fc13542479bda065471842438ede40fc38f41fb8e6231720b0c161119e30b20dac1b515b90746192831d179906d6192831b15a906765b8866d171d058646781b516b9054e92d84051f1e30ea0a5caa50ce229ba0a2cc0d0ce22d6209ac0e313a2023c1af4115872e480c08a91611192439208dc66f0d59044633880dc821f25541848c1e81d340f4871898a81bb051496589ba819f06ec0e880788187004408e40b19ef64bca03bc5a327cd01ce52e864b153d011e532893d1535008e1b8800105a1006618b82990d4a1e62008c011052e0672008c3b507220f5400c83b500220e740288023113a4d4c44a858d0272052a00cc0190022008c1ce8051076a22548aa81ad21ca14d47f390a10d1e01cc45393fd06221c84058807704aa0cb4123813519d233ac0238f7305e204e41594077912a0e740288011003243949fe87210162008c03b827f06864b1c17340b186f209a417792c7070d01de03b839d026a0ed40d68575003222543638ad1243221743a784ef01624cc412e92c705e502c614f92c7050501de1ce8135076a06b42ba90e50022225412a86c715a2486414a885d26621d3c2778312808f0ee414d80831af900661da8391079e0e740288f6d0126004401183b5112a0e44023801921ca1a3c09c86d9016100661c883b50046011c00880771192006203bc023002222548b093fd02720992008c023076a0e440088fbf048a011c06180bd07b222b443285b301b90046011839d00a20ed444a8391114e011c0888011260e455487283cb02721b6478382a305d1011e0d180cf0a6a4f12008c023073a01440888045008e4cc408788ad113a0042023c39d00a2229c0118345022201149fe8721112a03a403b87f7129e011c09681390db2455400d83d9050e08ec30a80b105d90446011839d00a2455c2a5857115cd03a6011839d00a2225402280772146439409c86d901d101de011839d00a20ed41c89091114622b403b815881d30e9c0fd40b19b62058472b4023876a054c8728895072206747b682a107aa1c840118259051209f496382b480471c8444a839d00a2054c872915501ae0ed40d68575033a3db415083bb023614d47f380a501be01cc18280b10a9603ec16e802305e6091c162837b02220ebc1bb828110b6217c91a8251069a0d5c3cb87650b8617cc074817504ce0ac2011c721112a054c872802302a645541da81ad0542439444a83bb0aea035c3e4818482370de417783870486046c06c42a1833a3db40a99155076a06b429a8fe7014a152c02290e5073a014444a8391079616cca1b940307b20a840878287061e430c9fe873f08ca0f6c926863082a7054c0a788b9033b225424c40cf833a068c81380ce84cb22540a5c73f0cfa0eec95485ab25aa1264076814b258a1b6478b4077a60e14d47f388c9076a0e441e780770ed216341da8895068a1acc1468641075a19e4023860a802300442c685351fce2324076801d00ee20cc85182650ed20f8423d940684cb20cc8518895002216342a083b507220f3c15c82c704ca0eb21f0c3b507220f841e742ed85da09a47e482ee87c3225463483ac80230ed49ec801103590f6e6108248803302f41da801922ad0f661da839107b24f640d680f300220dd429d915687b30ed41c885350a82405c8ab43d3836e04721e8c44d008610220b9c17307410f26114806c878310d47f087bc84cb300c1cf82651fb10ef644a8200801b00341e943bb801a1c321dcc00d0815024e0068092875b00343a543a7801a148a1d2c00d07a10e8600687c0871300345134387801a27821bdc00d16150de600689f086df003428f435b801a14821aac00d0a490d4e006851c86a300342934343801a2d4a196c00d17e50c4e0068b7485ff003450642f3801a2c3a178c00d17750bbe0068a3685db003451842e9801a28ca173c00d162d0b160068b2e856b003459e429f801a2cc214dc00d15fd0a260068c7085070034631427f801a2f8213ec00d170509e60068c9a84d3003450e425d801a2eaa12cc00d193d09560068b86848f00345a14227933e3e420e5cb9f03962efa06dc0db05d1088e55f8731157108062b38fa1017107fe2c382f525ae22da0f6c97f21c9078e2ea9142816f078c52280b71499078e05980b51585073e0f88a8283930f048f941c386c2465a0d4c9430df106960068ab5036e308a0a2c57d0942143420784ec824b38540728da0823b003455a41158ace4ca2088c00d166e2c2c9d28b4281df01441ce92cf03c64b2205cc051073a02e42c185670b3603bc308874082130e9418981fe820f1c540f688ba801f003c63e40ef80fa01441ce8fd9020e03bc9d792ce820f01441ce80b900fa4b3c0a388e9028a0632082d24b10c61eec47640b981b2049405c874900a20e74954817d07b6044408a40b981b21d24092926d0172041408e8704820b01441ce86110e8d02e6954810924da01f47ec839f0ae601441ce81a50e0a4b4c8e88105020e0f7405c41a58e8e01441ce92a9021249b409283db1fb215cc2c481a5035205fc20c8499180611c40e741a980a20e740c683bb093106962c491d10d7e22ec826810701520f7422d414b8ae20f7400e829f034504960e0849b00a20e74954810924da01f47ec814b0306049420d83dd11d24b3a0a5cfd92552042496a8051073a223405292ce824b)) (q (ReplayFast.packedGroup 6 0x39ec124805b1cf639e41b784e31c82136c189807f02b605fc714802b056a083c11d808720360c34740882510790ad603f876f05690dbe0128e7500b6056c73c844906dd0e663ff835486df39ec2f88355066b45ac1dc431382b60e9c73c402582b639e41d3840d00fe0fac2288601074600bc02d815b1cf21fb41ed820f0c522f440438e810eb21d7434a90570ffe009419a906707720dbc73485f5095e39fc4d986bf0c7219042b2839906260bf485243359cf2136c27186db1c820cd41818ab687b7103403f83eb08a239e48878e8107b312cc87687c30ffe0d421d1c40d00fe0fac228802f00b6056c73c83a30f7e1f0c3e390570ffe1d8442080871d06083c300902d1d0212cc1a842fb85f639021d3c3a51d050e8e206807f07d6114473c90ed1d02056c1d1820f0bae39e4316910f0b5e3a0c27088410f9a1ffc1b784af25a6030c35c43a39cf243b4740802f00b6056c043875920ae210474182b909323a1422e83bb077a172c25790f31cf90dae8738e68863b037c038859e849339cc11f822104910b5600b82eb10390b261a280a71cf60c7473a419780ce17d433f905723f219c41d741618716156c22982c912ae1dcc1f5819701f645920afc18102be167c0b042bfa422112c29e91648567485429b88d9241a186a140c5830b3611149c841f19dca3bcc1a68efe839f3b8c1af8ee082c3057c100815f030243948a680d70b0e06b41df82b3266e058415f81b7092a48c41a0828105aa166c39081f11582073c5524281836e1254918822305010afe0db8a6e850306dc0f88ac1154a29bc0e7c281115e073a0f8ca4d14ae291c4578a4e82c3060c0c0815f0b0e06b41df914d05664cdc24a908124624d140d683bf21ca41240b08e371bea3aa40ca8a4b150207c453442b38302057c2c381ad077e2e4c8a6429f8cc637946f18df31be2085413e429b86d60d8415942699d460706750834d1d3d06ee14f81c082bf057c134811682bf0ce4086918d02be06ec19c8183057e4aa435e83a71d01057e19c815e837704340dd8339021a46341248181023a01e41d1803d215e4552134c18307a60f14134834300a23e848c4837d0a6e14d4176829d05350f46213861e86df109c1b74355884e0d521e5c42707d90f0621383f2877b109c1f743bb884e0fc21a9c42706a50d4621383508773109c20a43af884e104a1d5c4270821029e21b80a6872310e40534387886a029a040c081014d0dee28680a686f310cc05343778862029a1afc42f014d0d5e21680a6869f10ac053434d8852029a1a2c43b014d0a36807828c835f10bc0d74135867604d20ffc0110371048e09181fe820b0ea408241a9a65606a2191c15b0645036e06d89d086870f1405c432d89f21a6a011c36700450c962ec83d0863b176428a431b892214bc24643179eda024a189cfef195e1c02187c66106fa4a541ac41fd8996453a0a0c4a311f2434c0a081fc85830b0427184e11cad0c262278296860b394416084e51df50bce122838f07660dd2178c069173612549d942ef88a212548bd4085810a029a176c2ed018601441ac8793259e1b741d542eda7ae069207ac18d012503c607880f505250b9e3378aa68527061c149411b924a046c0ce42d58aca030a162c0012042472c234902485731c8406c428d9fee44b414641d1881e029a0d7d2e121b21422065c1af035a2bbc06588c915c9032e44e8b610195043e18a81b7021d06d60da81d112ca28420dac1b513ad003600682e882df05bc05340c3853e030c84c429fa7ae0a7a0d4cfe70171057e08680cf819e0922093d253024d04c62519128814f029c15c8bfa814f310c053813113aa311a098c1311892029c391858700222a540d98a151f264c7c5e98c3f2432216c7bc880902be30d2098c0a705722fec3f38a950262311c39d82c5164602cc621864b036628547c392a1187a06a45d242c5814e0ae49238bfa8573029c1e281bd036e28541008a9485270574049405fa55a017a0c2c407256e10120b1c2530c963b6a09cc1bb021b21d4124838f0c7a058c43a93d7021a091424c865b0759043608688750eaa058c98f83b5030a0e3c0f883cf17fa04e4756416389360ed443a93d7071e058c1da90e522c21634121931f071e09147df82930f5e2b64469924c856b493412442b3a492070a158c56720da06849d98069215509760d98abe81bb0ac406e825d13f50ac606e89fb002204460d98a7a81bb0e9c2c38bb1177e04441df86dd13a206b45d688ab01ae04cc1de857d094229ec1588ba701ba0aca158c38b0322155c37180b508a60b248e289570ee60b5206ec495177a2e9406e86670cda40f45e04111874e2ec45df8b4f056a4c9498f859f01ae22ac09982b1174e12545de8ba502222eb2158c2b5002229ec0c883a7177e4c7c455932501ae2eb45d884a1177e155c37184530afa202c3a885b705610ad615980b914f50ace0db88da85632ef465386a5190d0a8e0de82e8854343940389160853f4aac0d2429b919a219214cc7af069d0a5e11a8632852b32a49138bf48513403c8084073927a01ca141c6c3157d09fe2d3931a84fb09f413f8ac915d509fe3258649158509f662d8ac70c9e2c02134c7930171099e0578f0884cb06cc54e425d837a236a12cc5ed0be217cc76040c3818606cc1744255896a0f02128c39504de) (ReplayFast.packedGroup 6 0xbc1ec8e810bae1a544609137095e01b422e80f4813b39e40298d8b004e39040b2809c81f339e40298d8b004e39040b280f901f6009673b802513ad03ee07c84431cf2014c0b08d8a81f300ac0298d8b1cf208dc07d8e29029a03e4164409d813a39da07dc053005608dc6c580271c8239e40b280fb0316024c01480f980a6362c73c87ed06ee029c73b8e7508e611a487f84228057014c6c58e7901f239dc0158345014e39ec73a91c7236e378c0708e0e82c3029c73a80f921f639da015c0f91cee110c0298d8b005638a407c8e77004e390473c81651cf60e8421e8e74805703e473b80531b16009c7208e7902ca058473d8345087a39d401785c7043639a40158e8322b61d7c1aa820f0ff6445c002c76b05ba0012015c1611cf639e40298d8b004e39040b280f91cee0d1421e8e75043639a41ec8e8100ae00ac80d8b5109b60e643ae402b841e00aa0b0c0f91cee39e40298d8b004e39040b287ed029a029c1648e750bb230dc02684691d0220e42048e69095e132c27d8e8322b61a4c2fd82eb06b620fc364414d81f2110c73b40f980a6362c0138e411cf205941bb809d804a0532013c0531b1639e404e817102f638a40138e72813b014c6c580f91cee009473c809d1cea029c0a6c09300531254174402780a6362c07c8e7700b639e404e8e75014e00a473d90311cd217f40a683b90f9a009c1cc414d80a6362c07c8e77004a027473a80291cf639e426d84e11d06180480a8e8121da1f0c41b81c70db61a4435482a509fa00441fc40f99cf2014c6c5809d1cea029c01484431cf502760148e7b00a6362c73c809d0052112473d409d86ee46fc73b402980a6362c73c86150052083c92682210ede009c7398e8322620e9473b402981f202740b08825005205320b0c0f902c2014c6c58e79068a02749d385c308ea39f20b0c0531b1639e41a285f1032d00a60298d8b005211dc6f1414d90020c340298d8b1cf20d140a68e69004e0d5404384db1fee016c73b402780a6009c6c5414d80a6362c73c834500b205dc04340f9813a11740298d8b1cf20d1473a81af01f200bc2e387a71fb60eea04ec0531b1639e41a2861502c239d422881af01f209d4714809d1cd205dc10d409d80a6362c73c8615013a39cc11f817b222e024c0a68ff6813b014c6c5809d1cf103e60298d8b1cf20d1430a820f249a088407c8e72835f18540298d8b1cf20d1422885ef084a3a0a0b0c0531b1639e41a28161032f10f473b409d82fe02720b0c0531b1639e4012809d82ee024a046c0a5118a037a036c3511fbe0ef2029c09d1cf2113c222844b1cf639dc73a80531ce605cc714806d09c2138c0cb8e831c8242d4161406d9cf202742278e7b00a639cc2258e75088a39dc2f8808d0f4e083c8f58e6902e638a401f806d0586056c720835500ca0cd2046c09d1cf2014c73988230ffe05e41aa405380a638a404e84451cee02340cb809d088a39dc03f80531c5200fc1e48e6900ce113c73d85f107721f3c41287cd0ffe112c73a8e7906a61e9c25784b3041e05820cbce7909b6138c0cb4053813a01fc0298495012605b473c408d813a01fc0298495012639e4046809d088a39dc0e382dd00fe113c73d85f1089639d473c803f079239a403383b90f9a1f443ff878721ce083c1a984af096605820cbd3071c81014e04e807f00a61262046c16d1c51014e04e80d908ba113c73d844b1cea111473b85f11cf2014c107808d045239a40cb84db09c6071c720827522c5065e73c85c7035e3a0c03385f10cc20ee43e587d10f9e3fb43c3882507961ef4873883d095e38a416e8e81058e2fb409586bd11a250ba029c45d013a113c73d84451cee17c40cb87bf20ae014c0e383b900ca019c72082f71cd1071e73c84e109c60bec7414053813a111473b8e7900a6136c2718a351c81014e04e80d9089e39ec2228e770be2112c73a8e790cc20ee402984d91c524fd41c44197813a113c73d844b1cea171c73c83cb0f7a12bc2598e2902c33a04163851a813b39e404e8e7706be39ec0b083091ce5058673c809d1cee0d7c73d834d1cea17647e98e830086189473485fd00ce0b940b090e7038e083c99b862f16ca383a0b0ce79013a39dc1af8e7b069a39d42ec8fd31d06138419284af0f061ffc0bc835a813b05840378e792292406490684211cf6168c1c3809d1cea26ac2834161884209ec73f8e790c0639ec1c38e7525be39f43418278813b39e41c38e750086185404e806f0132402c0c08238813b01ac73c809d1c52058404f91952032136c0ad8e7504aa39ea0b0c06b02c2480473b41619cf20d348ca8e7480ff02540af402b9fd64932013c1771cf1009673c837700fe39e40128e750626009c107836f09c639043b784492499009e73c80271c82138c1b740278626009473a805b081a01fc0ad8e7919fa33fc2248e7b049217c424a80270bc60bbc714802b010e1d64186867f20ae209418883b9075e0ad426d84dd09be014473990152036181c734823b0db239fc92b81971fba2c045298c5b0986039c0b04027804a39d42248249092a39ec2f8805b02b639e474085c5107a207c4118fb920ae1ffc013802b00520ee41a88e291bc6014425780ed02fe12040689221025d0c4616e830306d50ad618880251cea103403f8e79089239ec124883d092a2414740424980fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1764030815d00b217641168e9e80c3168c31482db092e117400a85db0bb2175c2e0820f069a0184053806d047d01862d1862905b601641168ea080b318a400a85d90bae168c10780610216089c16d80591e0a3be41a68eea80b317542ec84970936158c16885a305b6165c0f785db0bae0164029806904ce0aac06f83bf049206b410b871903360b5c06e40598b460b6c24d8721092e176c2ec85d50bae185402c81f5010a029c07383771d1237fc79082ab03b20c1c51c89fb144242247e48115148107d62b182d10b460b6c22e85a70b8201b46da8d8d1b7a05e415580670efe447c16e82e31b8e1b6c31a8d810dbe085c03880dd01be16f436e908880db0d342598d8f1fca36da02cc5d90936168c16d85d5092e158c16885db057601646df8d911b9200ec8dd87770cfe20c48fc8d8304ee4d4202cc5a305b6126c2cb849708ba176c2ec85d50bae1694040805901ce07d47008e8b1e6601b48dd82210eee19fc418907d1cba3d040cd832c83eb01642d182db0bb60d5c7468e0523761ddc3be867f203e07d41678f491c7a17dc46491af1cbd08fe13d8274844f175c2ea862909360954030410b8c52126c03081ef092e158c00a85d90baa175c11f82550ac60b4418e406183de18a424d84970ac600542ec85d500c24144085822705a24c5418e42d1815a029424142278b4618a408582db00c2126c2ea85d722d217640578efd1dde0d34113410b8c52018400a9051093617542eb916902160284057410b83de0a441f4810b1e310b261e38c2e80c318a424d84970ac601842cd42bb9b723c8c1ab8f24856b304c6448731190d09ee13d8dc5069a373a13dc377014e3ce213acf3f1e960d5c6ea42679da23b4c1a68ed484ab4c948b090ab0f621d02124d0510e821ec41b08fb0847f0ecc94883cf20a23ec211ac5fb0d260b520fad05122221c5413b942d1e9900562ed86290bb208d400a823f236e07d211fc01502c30584778423986ae3bc2114d0ff245d089e3a0826684431c842cc8950842f1cdc8b442038a2a132c039c5a300e6004c80841fd98522c7c3268c0083ef39146c282131c9507c6319816e83bf48040b741cf839e077c1af83791ba5077e6e683451e8d073e6ec8f5906ee3d3a0e6c1c91ba6370c1c38dd88393072479e83451e8507261c880a71eb1071e3988c7c838b07146e68dd3069a370a0e2c1c51e7a0ddc79b41c5814e0d5c7a34027804e2bda069c89d16c2034a039c5a507fe116a023c04700e6299a0d7c34f1b6d067695f8358832f077c26083b0805300a404982e90b1a0f0c8729161092a065c4358fd1135e0ffc0cdc913119213520cbc2e90126158c948858d0dd2065c234847703fa42220cbc2e9012612544d6814c81833bbc77e83571b6500a617481152112024c39d80c0801b0ba42cf82e9001a27541ac400d9442024c014800c82f722741da858726a500362be809303a205ec006818b81b203062b1931c801b1c8451c8093002200344ea93250e76035c51f89cb148221f433689e506361f7c3a88f7910be4bcc7e087110c8a21b406089f282f707449008ef082e33bf477986891de9059623484ca82c3369c1ab8ee282bb0ddc1a68da2829b07c40e7834f070e3bc2067c0cf004900d62e38035078104ee0af803d271104a67dd838d06d20b4c168811f044d042e0ce8b88815301441ce406d815201b207dc04908ee420207cc0b923120bb2075c1c902162faa064c33b02bd015e15d812e806715840e683fb09a2080c26a402b95b62b5c3368ade804f11fc56a4021836e294a00ac027218a136c01391b70056180c0129011237e00240198c730042368c6ba8d7f002a35e40ae84b501d60d6c3fd876b00b90056301862b0042180c808800918e6368c2e9803b201636548df8d7f1b5632d400981c50b4a175c6d784b300ae01b40648db1002a43fc0ad819b0251032625982eb0bf61a4c46e883b1fda20d4064864707e9015e6d589151ae6095c59940218c0640440048c73201646fc26d91b7014e393c68d8e171d3e015c0b282131fa616942eb8eeb004238bc00a80e11bd5005627a84fb0c06404400a801300da43fc8fd8479012603d619d863280db11ac22d4057805a3b9c7278e9f1dda173410982eb0bf6005c3c08783203a20340eb88dd0d920a94775869121d100ce01391bf236e518c27d81aa805f1e1c401402ba1a2009e0138377069a368c8e38d73005623f49728475244a226498b8db109c212744978c55016a2ac2015c02706ee0d346d191c7004a36ac1378377069a368c8e38d7304ae176496d8dad0bea3f4c5a2862b0c6636c4302820f09c2365401980670eee19fc82b841703ed009e6d280a71dc2471c0738dec804b014c6c58e79004e39040b2802b1ce601b473d823f044200bc16e82e31cd2445c012402f80a6362c0158e7300da39ec1108e79068a009c720805702ca00bc04387590eba19fc3ff910b06aa39a426d84e31fee39da017c0531b1601b473d8e79068a009c720805702ca000c0178e75013a138c0cb409d82760d52036c0531b16009c7208e7902ca01b474183a51cee110c73c80531b16009c720816500da3a0c1d28e770056029c73a900b046e43ea036c0531b1639e407c820f02c2014c6c5802b1ce603e410b8e69041e180473c80271c8205943f6809d087e445c8da8e750602) (ReplayFast.packedGroup 6 0x1e212dc7e700f109562c880788493222c03c4243910e01e2120c61900f108fe4348078847b274c03c4239a63a01e211bc98b00f108be4978078845b274403c42278dc201e210bd24700f10486090807883ff3dfc03c41f58b3e01e20f8d2d900f107be949807883db4c9403c41e59f0e01e20f0d2ad00f10766944807883a7480c03c41bf85ea01e20ddd27f00f106e692b8078836b48c403c41a5a23201e20d1d14d00f106868368078833f427403c419ba07a01e20bcc58300f105de2b0807882eb161403c416f8b0e01e20b6c73d00f105a639d807882c7125403c41618b3601e20aac59900f104e62cb80788257159c03c41278aca01e208ec56300f104160828ee30722369a082c345070e368a065c72b020902f68968ff7052101661988078808f168c2044023995a1b1c5fb400180f2151429d836d0a82151c2cd86190002008c9ac82f4804701e429d80010342068c02280bd0195006e80993a6800301e400085410a8e151429d859b044218641b9836d0dce1ba400d807f0e820ce465a80e501ce333c66580d101f64dec0b080c30dba0a3200dc0790a8214ec117859a8003006c023800100f2008c2a0853b0b360db437386e900b1008e011854106da0b0c0d6400180f215042a385450a76166c11080470896006c30c809300021b9c3748371023a505409382d927a630940aa884502b9049e16384cf27b5047619b8740808f32d403c85470a8a150429d859b0c32024c0bb8d1e803701e42a385450a8214ec2cd8619012600041b986e70036058c09c8127025644a413986e70366047402381771ab5058e0b4816d1979058603c85410a8e151411086190dda0dcc375862707ae09c200dc0790a8e15142a0853b0b361864049800106e6006c0b0826b00f20db417882f482c31b9c331815502bb06cc02341559ab605b4671401b80f20db4a0e803f003622da09cccdf02ee32c208ec6e7008e198c66040dd85060372086ce331c76138471840d980f201f418b40cf80f20e6c92840c388a205ba05fd069274d01b60b0806d02c205740538da4816724048b7409784ce0844134407b868a3bca03cc15505d202fc06c80970e72030c03d833d0726043403c82a5093215bc93c80ce812f07fc1d68139012e047405980bf076e03643748079054a0ae413c855f101e192c425885110a609043c6882f0ea6096c2d882a9055e058c1e683750d16163487281e10cce461209cc139017d030e1da80be80f3030c0aa807902ea06ec17f417582aa06fc17440c381b20f143a4815505d2030c1a183d282d7408c9d3415583660474008909a82a705f4a08404b846e08f402592b082a31de4043412da3ae09bc2ef9142824b07b48b041238956186a08bc633002a3f4a07cc04302a503be4d780150c650266035809881db17240e940df9c620d3471740c58e7a080203ed2ad00f902fe0dc81a481073b4c1e38efc80ef0edc17c405f80be03e203ac6e90b1a1522034c2c10609017e02f801100d2462405c406980be3db404193310b7a15c403b81a11032480c05f88b7019601a481a849508f611dc062914d00ea07c2062c5870b36069c0aa900d04a9020e02f8f6d002215c403b81a11032480c05f88b70786032c2c3903508f61c5c2a4812d098e1ec4957407780be3db42c38361278a06b4062858706c206b41cb839f21560d9c02f8f6d0ae2453c0768123092a020c33280ad05a2409403b912102e9020e1cb80110692004402f806906c20d9485583970b0e06b424a93c501be0a240bc82430c6606d453186a680bf004404180f900be159c077408381f2020c03481250125020e04188670335032e2b3836d06ce22dc0d04083810603e42b3819f0b0e024c00880690196045c07e91610786198c1a48323048605aa08bc08301f205440bc856726b20664034809300220d2408b415181f201a4049801121561b3419f81248197159c2c381e4818b159c2c380c507ba11ac34080ed02a21c2c065417982f21b8407c41b59da636841bc8ed682f33f64008874082eb0e040a64123a05613140914125824a05d40bc8da680d301a403582c325fa41b2034c587229a06b40348361278105ae578827d1db1045e08b817502d635e208bcda102d238b207cc1170106004407c82a28107020ca2941178022045a092cda102ee3b52041c1d91eda004402f8093010640141cd85670342004402f8587024a1b341a381b51b410766008805f1eda024c0de801115b9066e0088346824b121416181aa8217023c07140998ac202644888b60818317fc040c633002a18aa030cab300a501667b98740802b00542ed85d90baa175c314849b092e158c02c8061021607640608125010248548624081a2d2083c040819a824b030424d900b22d207bc07280a1024a4f1c16441ef9aea385c1ab8e18818307bc80580c083df367c0728e1283b3175c0858059045a3aac75786290bae175402c810b093645a411680611d4e1bc465386851d5245847e6410b80c218a424d85d50bae0952036cda306ee3b82030c6290b460b6c030806d021608e46d3410b80c201641168ea2810302046ce8d971b36042c6c44081810202141ab8e6d1d863acc15591bb0ef60f1c195419ba2d23ac475b8eb91cd63aec085c6f105562efc1e39229185d01b603085d91dc501862d1862905b617640308ee10c52)) (q (ReplayFast.packedGroup 6 0x504039cef3251601ca0a0c35f1da638c41238ded006229bc55f8ab910362a92046ce331de202346f741298176125c23a9404806b047c0c381e50e42001c07a84970176100409c8035240201ea01ac035028103d607a81e50176125c08f8f95026e08cc16b84c3027211a411040bb823e05dc14184d50a7a1ad40b08147019202ec0608633022e08cc094933d0e8102ee0a3811f055e45240a640318062065408182850175051e08f82af031e061c19d863303bd00fe139803f0e3248fc0d1400186ce0002089c4a30562044a08ccaa102320d140fb4137831e010c9c44123809204ac7ce84ad08dd0126024804d034104666c18d81070e3612089c16300b904160bb811312ed00bea10902d067200ba07cc66d0ce229c2070c53322c1033e0d78db4818b0034844405f93ae06cc02f8a54811b0654039c1d11549002e00581c5039e471c1f3404782ee3c4c11784e1061d005e006891a8017002c1f5809d0399002e005809d1e15002e30a80171b8633046e980471bba452c6bd800b023a11a4062900b1e26366c04684db02f20b142a48cb309ee21bc6c3400b8bc6100c203800b001226a43eb82aa808f33040398f1309f60314306922f008e40440048184818b0474234822880e7374c66086150d2601cc08e84692016366c04684db02f20b142a48cb309ee08d46c3408d861e48042728d8680e7330430a90211b262664257900b1966093c6bd89a902f2011a00bc0170119011e1019038802f0d1400b89a9127611dc71280e11c0d005e1a28d5b02f20b14749821f002e05dc251854908d201cc203800b00121f5a00bc99920163b1c08c8e0702f2136c6ad811d08d2152487f84f71e26398c17580170f061db488180e11c7e3894026804705b5023630a81c8807b00f484080cf026d01ee03d808c817f03e405f80c481f302fc78540c59e2a1a1c78840bf817e03143418f18818b3c3c05fc6850d123c32053c4871dd101ee053837700f5029e6d2835f1b5102763018080811f02a40da810e811b3bfc6d383791de1022656081b71861018e2a1920706ba1d0202ec1051dca3bfc0538da880af293c0db8ad6805f3e544cf4005800610340bc811d02c60584002872109462434491822f000e00d2002c005005e000c206814c805f055c001840d0086102401788b30c2218d2017c0430c3a05e408e81610e42001c017931f1f1e472c01a81890402060a01ac179114a13e4159402f800610340a38504803706ec251849708d20902001c0030036025498f81470c224b241a5829106c2128c07c8740804330a40db8ab88037006c0018021012a02248a2808f118a184408d8f0d1dd20e1c78140218036000c04a814c8037000c04a8005828e06aa001c0050005004e54e81b7180100160af9467259d000e0af8003007e4e7a001c1470026026c227844502a6057c26d815b031200148ef8021005e006c7908f251e4e396c79684b306b61ff43fd8fed0ed60f0401a80031bfa01740468e22805f026c22282890a8a14dc091850502be06243f9830104120bf402b8199035100860108f350b9e3d4a010c5c70b8a3ce200dc4db00363afc7618ebd1c923ad425983550ffa1fec7f6876b078200d40018de700ba0234708401b80363cd47a28e611ea6018c17184b306aa02743fe80031fda0f0200dc5f30432006c72f80bf2215001604d844f088a004c0af84db02b600140f980211cda3a347478e87005e390a010c013013600140f985a305021114282815302be00840ec8f211e4a00ec75982150be60c9c79690f31e5203143089434818b3acc2f98e5b0b820b7418590cd1f9a19fc795881f018907ce2228123117e0a242a282810a0a057c0c48163089e054c3f991810da6092c17e81f30bd21bfc331888f0e8107ce16686fc83b3168c1408013088a054c0ad81d9036a08720ecc1790419031634183d08043026c222844f1de500161408445051212a428281790026113c0a9815f000a008479a8f271cc2174c01d80c505763afa062c21100c60b8c06291af03e617dc13b90f11ea103163c0901d03ae46ec15286bf1ea5008614084450a0a004c0a9815f02b60afc0da821d1e423c94759803b042a17cc1938f2d21e63f748528f29018a076479586830041087614484a90a0a136c84b821d0b92096400d8f331e920b0401d8ad30f521a0c7a590f31e8d0b064a08e5e857f111428281790577183c1064005888a113c0af84db02b63a347478e871c8600bc1aa8e6d0ff600143f9415382f205dc2518909121a0a0c0a9809a802705e4021844b00264cdc1bf401b80360d52017d10b005e0d52037c04300de110404d40138016004c04d42b984fa02dc6f942b3823a3eca098c17902610ac60bc8081022e13fa157c4a3050506ae040811711ed04c60bb8130830705f40c18179007e23140d58b1d289604ba010c02115b50aae0bc84c8824b18cc0a64079824a01e2091c12300f10316062807880fb01f403c4221844201e2085c10b00f1026604c807881d703ac03c4281850201e2151c2bf00f10a461598078806700cc03c42898c3601e2141d16500f105ee0bd807884f74a4403c427985de01e213ac4d300f106160c2807884e70ac403c427193aa01e2135d21100f109a690a807881d303a403c4115822a01e209ac13500f1036e06d807881c7038c03c42018402) (ReplayFast.packedGroup 6 0x2540ad817319a6335471d876f1c5608648f5806721b6208440f882303f205bc0da813f1fda407433f87ff05c20b7c8fc8351096612c471c803b00a646ac15e82cb27d6213c1ba83c30db100ee2e3803b03ae20a4a0082a708f9013602080310102011c0ad807d1da9011e22580058062020400e8497000a0df40549149029a11dc0398031000a45240a68477015200741be8081011a00c40029149029a11a423b92df015200741be811d01020dec1af8d1d0096091c023813904820134261900c809b020471880411da63be41568aad000e29ea023c041006200740418171151d01060c0804a80630074018837d000a113c24b4031889e136c2238031022e01a2018c08100fe014426d8447089e01048ac8325000e04dc1198025009a113c040807f008204dc119802522b2117419284af0bb2010c26d844710664b7c23b8fd3014604340238ed31bda1d8c0184047895e13840238edd1bf2095c018c2a9006101367198ed51de211dc15481d11bde065453a40418082113c26d801d0182045c99e808f1e0d010622784db088e010477084e1022e3bb2020c1b5089e0d3426d84470102037c1bd807f04ce056c11581c1011601041078233004a0aa48d8877b0f560ca41728fd31df5010611584db088e01fc227826700d60144040804d013604ec77d8041048e0b9401280971491022e22784db088e01fc04080150bae176c2ea813b09aa00941378763012e2b1203fc07f052d02060be804a80fb3b4476b83a11c59019655081f709ca376c76782131d31012e00e8065000a0df40b190e5036a45240254065834605bc0d6836100ca04ac03e935880cb125c87281b5088a019426d804a80cb05bc82481b5063e02549a2801d25da01fc1be80030102056c0324081803a0082032c40d00ca02041d583b90cd6096478640818f9a1f443ff878706aa394c2818ea310623b52032c06700ca391a026c44f1f59012e36c8068805f3dac704402794de2a7455f88771581008e0638ac0803b008c01783b301560f3c1b290a9263e00740b19149021646540924023a63e00740178163229202ac050866102d219f41da812102363c5c78184e11ded007600e931f005e02a45cd81ec803b00bc00e8091092d007624b8027005e4c7c05580a10cc200740da816d0cc605a498f86d91bf237cc14a822500450076017809501164c7c05580a10cc205a40b6872101520e3c7df863d040a1b6400e4027805e0254055931f01523dac1c783cf27ae0a6a00ecdf91bd2379414a8315004e008c10c801c805f4c7c017804b036a05bc11f93d7009a05a412d819b046e09ec10b80a103aa4d5408e90b701a20cf40cf800927c2493415c404d805e013448c931f036a012c9eb91990db200440f6924d004e36c407d80e71bf101360da931f0db24f5c0b7823f009600bc0408163000202a40fa81ed076a050c09f80fb22ee02ec3aa935b0416038c143890105e601341ba818f079a02ca05dc33d10ea119a040c02f263e108c03d404b805e030c98f8ff71232012c0b4816d015202041d9828d083a09147dd824d02c603443319305017a168c15c81e7249902060258169263e00bc0618ff70cfa056c08d8f0d1b5a3aa410d8ee8809700bc061804b02c60ed498f80a1066602045fe80a903de0f541b2838f05320344331867d016702fc14a8c5b126a37e2040c3b7034a03a41b2828c80970174017d31f016614dc29e81610e4208fc1ac827b0c2a012c19e833317fa18cc0178163089203c405d84ad0102135205dc5a727fd012e05d8163009618ca05dc0b30a7a08fc98f818f0a6e058439083590c2a02ec0da8080816706d405d8615263e02cc390816d01920cf40c786610096020698f80a9046e011414a8315004600761c5932f003901166d880e701ca37e470f80452101012e19e818f02c6020430293d710ea012a064c63302c602ec0598155017602cc07a862d0b5a04e400080c881eb02ec05986330b4a00040aa813902c603262a488df03d902ce11b80a1067a03241da83d501660d9425c82068193028419e91b3076a02ce050833d0c66058c98f80a9067207bc1ea80b3071e034490282b91ed62bd205dd31f01761b649aa8169241e443205dc601263e0ccc31e818f031a02841c7830302d202ec13f862c81773dc402540ab867a057a02ccabf0e462b0200fc88901f20b9c535401d97b61b1c62f4007a7ae001c08f801d003e3e5415187410d6a2c1200fc059003a023c05d86d9000e058c0f080c9003e03446fc80e71b61007e00386af023e058c00f8059003a02ec36c86a103ca1d04a0286b50cb213541fd843d0892038c33e92810c25007e149807f0311007608f801d09aa1adc082817503721ba402c800702c61abc0f081b5078606fc0cb93b70516114403f8091117e00f4055801f072a240c128401f83d2007c07a401d8372001c08f81630d5e112c1fd8449031e061c0a19363065e078400e83c3037e0a2c84080ab056e094492680f5816e0a7a02cc11f000e058c0bb817904d208f425182af053a15ac46686b707f610f400e874100b204c408340bb800e047c0b3832f0e820a8c7ca403583a215f4449831a800f04a40f28721000e03d424b80bb0802117408f8177095e07841528035000a03248a48661031201ac09c846908ee1524253801d01464f5c3a08881011a))) (q (q (ReplayFast.packedGroup 6 0x6d45428ab901964b1c18c825f14de295409a8a7a801305bc0da8053000600046068c29163e2f34004801b0112058c3368581258e50645ac885d10be0c7c36e874f0ea204cc1be810f006500260018c29181a014c5488001163e43948b08611037204cc09f80d7032e30bc46185290c96300433380b102c64cf430a814d02de1b14846861106fa1ba46068c29152230bc4618c0100ca11a40168075093e4a1401a83df01c60512003c145036e052a000c16f0002000c03c908d0c22065c1be81b522c2035c1e1825521ca001401181630042007c30a800700ba4dec0529081009640c47ea866703c61a347b7882b105a0d043ee8f79002a0024007857d2472004a003c16f0002000c03c908d078618440cb80050046058c01b90e5003e11249da837d036a422c12a86e9005624549db802702aa01d401784a5000e1b6ca0b803909aa039c02283a51bd900de0b79161078603847b288de805f05bc0b1813f009a403413781db03ba08c40978f62804f36cc0738dfa803f05bc03c908d078618440cb80050046058c845825522c2030c07d801f025a475c38e826f02aa18ec026401f82de001403c9161018603ec0158611004e007c10783c3004606d41508177095e001c1fd80e310fe2164056823b00ea03dc252826307ce170c1a88801104a4e9c2f585f10bde1b6c77d402b9b4e039c6f74027805636a2011c16f01de01ea000c003004e03648468001000a006c08e816304721d047d78023006e01b2011c16f02c611a426488ee8037000c84681b50112008400d822d01ae00bc0db83a9154a008c9168a9c805f303402a89451799006e8468149036e303400d8054804f06f48458c0d18623db41248c01003722bc5ac400384e20ed40fa8011003a009c51080c5147228fc049815702c6015c500801b148228a4a0c885b1ef249844fd8f730006017a013c271002206cc017802700ae05a4031863700d5009e017801103662a941388abf157207b406b81f5003a008c2948a67027a017c001802704da220ca288d24805f09c40d9806906b2004455281f5026607b406b802f00ce008c18a853108a600d40b18a9c805f07d400e81ed00e205640798011036605ec13886e902d2015c03082f301d6018c06980dd02ba198c017406984e2004455f81ed01ae0ed40fa815700d205a402b8061037601ae00c8a7a80d32a14552801d00ce114c54e816300362ab4413800314f63dcc52a406795722a94560894d1509019608e8c0080c705bc0b4826a80c305a403b405d91922e6c0c7405b80b60182020c05b00ba4314020406180ba4314036405b82de45240a683c301dd015e0b4818a803705bc04c801b022500ce0e8836309e500260048032809708c40254055803a3002029c1e1003a02e200cc25d03662ab400c81b300a6009455c81570c920672029c0190a1e055c1ac40198aae03fc1c283b503662a1400c88270dca0572028c191094203341c1404f84e2422a026c74100c601d2025d42304c2467a006c01d0019011e1118a908083096c100803f00d900c623b81d303420e5c0b2828e805b41342f18549099215b2001c163237200c4001802c807b06cc55c403b83662ab2018c031041e058c04f40399b4a13846d840318062083c0b186328063000c002802d82c601ea001c1630006083c5e58038800700b404e8031081a083c01c8003013d00e60168037813a0172018d00b229248bc900803700620df201bc93b03d900c608c8aa100ca13941c383451b8d00b610790fb08ea00b4107806f2016298c8e4803103e2013c0f48bd50c2e070c13a81ff0a7a24ec90081b08063083c037900b249900b6805820f00de179c926402b81ce37c2012c025003a024c1328c5b004a096c62f872318b9009662d81fb1801007e00286150186007c8cc800703e1007e054801d06fa18540028025003e00ac926821f1b4a138c2708d7f0ede36c2015c0250152001430a807b0186056c01582530062369401688290efa0c3404380e700aa37b407d8e18806302a400f85c9003a0df4002861500f6056c27180311afe00e40768829006e35e40bf8279246e368201cc5f102d500c6016805b02a220a2015c0a9004a001430a807b02c6056c06880b71ae63e6c6f6401f800a185403d816302b6369c778821f005a016c043875b203a20a412980d1016e37ba002c1b5007602a401c803100960014020816301220254023850301c620cc0158007007a3c0c00f933d22c2035419680ad02aa01d201ec67d222206e48b084e722863c04752827c80570014048803b015202040188095008200e4023850301c6058c015867d222206e48b081eb228600f413782b88057001404a804d012200ec05480810062010401c80470a06038c781801f267a06e49aa8acf215a07ac030401f803a007c0db802a808f0014048809501c64d1201dc04101024e7a01cc081008e00c402680050082111400e803b00724e7c1be403b9de638c40b98ee0807302040238031009a0014048809502b600ec7728e35096a00e43fe8350807300e47f68767078217042e985cb1cf63c2c0f58bdf054a040c6f8403b89c201440408047009a012c0028091012a007401d8e2f1dda1dbc74f821901c6015c0b7805326f645046f540538786069c33e80a71c2d00ee02684df09ba138426d80810082000402580050122) (ReplayFast.packedGroup 4 0x46000800f0016011c00881b718510046000800f0e4202bc989800b0012136c008934327ee06d484640118012003c00a857d0002002c0238025016a1c8405780d52626136c008935511ae072c0db8c2f03ca1b8c02882b480230004007800b008e06d40d980928013000400783590026007400491e50366004455f8ac10e462ae2004c25b003a0004390805700c206ec00480928027003c00087210026089c02340158002071c6064013801e0004057835903261844846400f824e0004390823880170004390822680130064088400782de40ea001c16f1ec900060b780030002001c8468009181a30a45088b1f001630c437490e522c203f408a80d7185e14a499a8667028a300499e8163084a0fe408b8085007e003c1908dbb0062033a007c0db00920532005c0030002002458f8c29181a001c84692c716b2090c1168c2f01ae21f2004c003000e423400081bd13ca28e4510800914824b1c95a89f3048628fa004c16f000e06f40498a21147200044f28003211a1ba4872916101fa045401480d7147e27ec42685290212199c500810102ae053c09181630081001e0b780010006014c0da8009036e2ae45528a67001e02241e191610c2206e406b8abf0a524cd43258667000e2a7499e80e302c63d949aa805b0cbe010c005400f80a6)) (q (ReplayFast.packedGroup 2 0x34005803c800b00043908003000e199c11b86c5004a0024002857d09b6003400581ed03ea018c06b813324721f843a784ef0075001600484db0006003400581b31549000e000800f015e0f0c39093130016011c00484db0026005c11c81b5023a000c9aa80110cba06dc00280d103fa0f9a009c00b2115) (ReplayFast.packedGroup 1 0x12136c0058003001a013c00280010e42062a002c00b0002001400380590006002426d81b30019001e001800909b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26105 : (runProg 6 (evenMask 217) (s26105,get4 s26105 0) p26105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h72 h79 h80 h88 h103 h104 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26105 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3730,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,(R (R Z4999 u60 60) u124 124),Z979,Z979⟩,⟨Z1756,(R (R Z5722 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z6994 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z154 8),(R (R Z4110 u60 60) u124 124),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R Z1171 u24 24),Z5127,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1969,(R Z5837 u103 103),Z1969,Z1969⟩,⟨(R Z2839 u103 103),(R (R Z7509 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z478,Z4494,Z478,Z478⟩,⟨Z1404,(R Z5413 u120 120),Z1404,Z1404⟩,⟨(R Z2237 u108 108),(R (R Z6356 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3205,(R (R (R Z7668 u24 24) u88 88) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z599,Z4667,Z599,Z599⟩,⟨(R u29 Z1505 29),Z5576,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2396 45),Z6769,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1009,Z1009⟩,⟨(R Z1814 u103 103),(R Z5743 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2652 u60 60),(R (R Z7117 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4175 u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u93 Z1292 93),(R Z5167 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R (R Z7569 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z502,(R (R Z4544 u60 60) u124 124),Z502,Z502⟩,⟨Z1425,Z5463,Z1425,Z1425⟩,⟨(R Z2265 u60 60),(R (R Z6472 u24 24) u88 88),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3264,Z7688,Z3264,Z3264⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4706,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1552,Z5606,Z1552,Z1552⟩,⟨(R u49 Z2505 49),(R (R Z6818 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3857,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R (R Z5055 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1848,(R (R Z5780 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2720 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,Z4336,Z283,Z283⟩,⟨Z1344,(R (R Z5191 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2161,Z6012,Z2161,Z2161⟩,⟨Z2997,Z7601,Z2997,Z2997⟩⟩,⟨⟨Z542,(R Z4592 u103 103),Z542,Z542⟩,⟨(R Z1461 u124 124),Z5501,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2320 109),Z6536,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7752 u108 108),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4908,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1594 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z6842,Z2522,Z2522⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1127,Z5096,Z1127,Z1127⟩,⟨Z1943,Z5816,Z1943,Z1943⟩,⟨(R Z2783 u120 120),Z7364,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4412 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1365,Z5375,Z1365,Z1365⟩,⟨Z2197,Z6212,Z2197,Z2197⟩,⟨Z3105,(R (R Z7643 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z570 16),(R Z4623 u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1484 93),(R Z5547 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R Z6648 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3359,Z7845,Z3359,Z3359⟩⟩,⟨⟨Z926,Z4961,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5682 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6912,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z5005,Z985,Z985⟩,⟨Z1762,(R Z5727 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2613 113),Z7028,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z175,Z4119,Z175,Z175⟩,⟨Z1190,(R Z5140 u103 103),Z1190,Z1190⟩,⟨(R Z1998 u40 40),(R (R Z5850 u60 60) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2851,Z7522,Z2851,Z2851⟩⟩,⟨⟨Z486,Z4519,Z486,Z486⟩,⟨Z1409,Z5424,Z1409,Z1409⟩,⟨Z2241,Z6412,Z2241,Z2241⟩,⟨Z3209,(R (R (R Z7672 u24 24) u88 88) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4683 u60 60) u124 124),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1509 29),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),Z6793,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5039 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1820,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1820,Z1820⟩,⟨Z2670,(R (R Z7203 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z227 65),Z4183,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z5172,Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),(R (R Z7574 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z507,Z4550,Z507,Z507⟩,⟨(R Z1437 u60 60),Z5476,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2297 45),(R (R Z6485 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3272,Z7700,Z3272,Z3272⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R (R Z4712 u60 60) u120 120) u124 124),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1557 29),Z5624,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5076,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1856 104),(R (R Z5787 u60 60) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2748,Z7323,Z2748,Z2748⟩⟩,⟨⟨Z293,(R Z4354 u120 120),Z293,Z293⟩,⟨Z1350,Z5325,Z1350,Z1350⟩,⟨Z2179,Z6028,Z2179,Z2179⟩,⟨(R Z3023 u60 60),(R Z7616 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z546,Z4604,Z546,Z546⟩,⟨(R Z1465 u124 124),(R (R Z5507 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6556,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7778 u108 108),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4917 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1628 u24 24),Z5657,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2526 49),(R Z6849 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4075,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,Z5104,Z1140,Z1140⟩,⟨(R u104 Z1951 104),(R Z5823 u103 103),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2792,(R (R Z7489 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4436,(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1377,Z5383,Z1377,Z1377⟩,⟨Z2209,(R (R Z6245 u24 24) u88 88),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7648 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4632 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1489 93),Z5557,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6676,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3417⟩,⟨⟨Z932,Z4965,Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5695 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R (R Z6971 u24 24) u88 88),Z2574,Z2574⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,(R (R Z5009 u60 60) u124 124),Z991,Z991⟩,⟨Z1787,Z5732,Z1787,Z1787⟩,⟨(R u113 Z2617 113),Z7098,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z182,Z4151,Z182,Z182⟩,⟨(R Z1197 u88 88),(R (R Z5145 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2002 u40 40),(R (R Z5854 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2893,(R Z7546 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z492,Z4527,Z492,Z492⟩,⟨Z1413,(R (R Z5440 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2247,Z6432,Z2247,Z2247⟩,⟨Z3235,(R (R Z7678 u24 24) u88 88),Z3235,Z3235⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4694 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z5586,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u16 Z2442 16),(R Z6799 u108 108),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R Z5047 u120 120),Z1030,Z1030⟩,⟨Z1827,(R (R Z5751 u60 60) u124 124),Z1827,Z1827⟩,⟨(R Z2678 u124 124),(R (R Z7229 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z247,Z4276,Z247,Z247⟩,⟨Z1328,(R (R Z5180 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2147,Z5964,Z2147,Z2147⟩,⟨Z2989,Z7578,Z2989,Z2989⟩⟩,⟨⟨Z511,(R Z4560 u103 103),Z511,Z511⟩,⟨Z1444,Z5489,Z1444,Z1444⟩,⟨(R u45 Z2306 45),Z6496,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3279,Z7732,Z3279,Z3279⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z4723 u60 60) u124 124),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1580 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3595⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,⟨Z1091,Z5083,Z1091,Z1091⟩,⟨(R Z1868 u108 108),Z5801,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2757,(R (R Z7334 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R Z297 u72 72),Z4362,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1354,Z5353,Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z6184,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3043,(R (R Z7633 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4610 u60 60) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1472 29),Z5526,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2332 45),Z6580,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3335,Z7783,Z3335,Z3335⟩⟩,⟨⟨Z894,Z4945,Z894,Z894⟩,⟨(R Z1654 u88 88),(R Z5664 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2531 49),(R Z6863 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),Z5114,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1960,(R (R Z5828 u103 103) u120 120),Z1960,Z1960⟩,⟨Z2797,Z7496,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),Z4450,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z5398,Z1389,Z1389⟩,⟨Z2213,Z6256,Z2213,Z2213⟩,⟨Z3169,(R (R (R Z7653 u24 24) u88 88) u108 108),Z3169,Z3169⟩⟩,⟨⟨Z580,(R Z4643 u103 103),Z580,Z580⟩,⟨(R u93 Z1495 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),Z6712,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3456⟩,⟨⟨Z941,Z4974,Z941,Z941⟩,⟨Z1735,Z5700,Z1735,Z1735⟩,⟨(R u49 Z2578 49),(R (R Z6976 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,(R (R Z5026 u60 60) u124 124),Z998,Z998⟩,⟨Z1799,(R Z5739 u120 120),Z1799,Z1799⟩,⟨Z2647,(R (R Z7109 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z189 u72 72),(R Z4160 u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1255 29),Z5159,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R Z5861 u60 60) u124 124),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120)⟩,⟨(R u113 Z2928 113),Z7555,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z498,(R Z4538 u120 120),Z498,Z498⟩,⟨Z1418,(R (R Z5451 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2255,(R (R Z6452 u24 24) u88 88),Z2255,Z2255⟩,⟨Z3259,(R (R Z7684 u24 24) u88 88),Z3259,Z3259⟩⟩,⟨⟨Z714,(R (R Z4700 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1533 93),(R Z5600 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u104 Z2475 104),(R Z6811 u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z5051 u60 60) u120 120) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1834,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,(R (R Z4304 u60 60) u124 124),Z267,Z267⟩,⟨Z1336,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1336,Z1336⟩,⟨Z2156,Z5992,Z2156,Z2156⟩,⟨(R Z2993 u124 124),Z7594,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z535 u15 15),(R (R Z4580 u60 60) u124 124),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨Z1451,(R Z5495 u120 120),Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6516,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3294,Z7738,Z3294,Z3294⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z4728 u60 60) u124 124),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1590 93),Z5645,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z6832 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),Z5089,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1917 109),Z5809,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,(R (R Z7342 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z310 8),Z4395,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1358,Z5368,Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z6192,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3048 u124 124),(R (R Z7638 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z562,Z4615,Z562,Z562⟩,⟨(R u29 Z1478 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2336 45),(R Z6632 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,(R Z7818 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z908,Z4952,Z908,Z908⟩,⟨(R (R Z1658 u80 80) u88 88),Z5675,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6869,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4099,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,(R Z5123 u120 120),Z1160,Z1160⟩,⟨(R u104 Z1965 104),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z7505 u24 24) u88 88) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4475,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1395,(R Z5408 u120 120),Z1395,Z1395⟩,⟨Z2231,Z6284,Z2231,Z2231⟩,⟨Z3183,(R (R Z7657 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z584 16),Z4655,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1501 29),Z5570,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),(R (R Z6752 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3489⟩,⟨⟨Z960,(R Z4983 u103 103),Z960,Z960⟩,⟨Z1751,(R (R Z5706 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u49 Z2589 49),(R (R Z6980 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z5000,Z980,Z980⟩,⟨Z1759,Z5723,Z1759,Z1759⟩,⟨(R u113 Z2604 113),Z6996,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z158 8),(R (R Z4111 u60 60) u124 124),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1172 u24 24),Z5129,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1975,(R (R Z5840 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2841,(R (R Z7510 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z482,(R (R Z4503 u60 60) u124 124),Z482,Z482⟩,⟨Z1406,(R (R Z5415 u60 60) u124 124),Z1406,Z1406⟩,⟨(R Z2238 u108 108),Z6384,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3206,(R (R (R Z7669 u24 24) u88 88) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z605,Z4671,Z605,Z605⟩,⟨(R u29 Z1506 29),(R Z5577 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R Z6772 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1017,(R Z5034 u103 103),Z1017,Z1017⟩,⟨Z1815,(R (R Z5744 u60 60) u124 124),Z1815,Z1815⟩,⟨(R Z2653 u60 60),Z7119,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z194,(R (R Z4178 u60 60) u124 124),Z194,Z194⟩,⟨Z1304,(R (R Z5168 u103 103) u120 120),Z1304,Z1304⟩,⟨(R u109 Z2110 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,(R (R (R Z7571 u24 24) u88 88) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z503,Z4546,Z503,Z503⟩,⟨Z1427,(R (R Z5470 u60 60) u124 124),Z1427,Z1427⟩,⟨(R Z2266 u60 60),(R (R Z6476 u24 24) u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3266,(R Z7690 u108 108),Z3266,Z3266⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4707,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1553,Z5607,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z5056,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1850 104),(R (R (R Z5783 u60 60) u120 120) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2731,Z7311,Z2731,Z2731⟩⟩,⟨⟨Z290,Z4343,Z290,Z290⟩,⟨Z1347,Z5318,Z1347,Z1347⟩,⟨Z2170,Z6016,Z2170,Z2170⟩,⟨(R Z2998 u124 124),Z7602,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4595,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1462 u124 124),Z5502,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),(R Z6544 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3313 u124 124),Z7754,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u16 (R Z800 u15 15) 16),Z4910,(R u16 (R Z800 u15 15) 16),(R u16 (R Z800 u15 15) 16)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5652,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2523 49),Z6843,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1128,Z5097,Z1128,Z1128⟩,⟨(R Z1945 u40 40),(R Z5818 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2784 u120 120),(R Z7378 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4416,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1368,(R (R Z5379 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2198,Z6216,Z2198,Z2198⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4627 u103 103),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1485 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R Z6652 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3376⟩,⟨⟨Z929,(R Z4962 u120 120),Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,Z5006,Z986,Z986⟩,⟨Z1763,(R (R Z5728 u103 103) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2614 113),Z7030,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z176,Z4143,Z176,Z176⟩,⟨Z1193,Z5141,Z1193,Z1193⟩,⟨(R Z1999 u40 40),(R (R Z5851 u60 60) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2864 u24 24) u40 40),(R Z7524 u108 108),(R (R Z2864 u24 24) u40 40),(R (R Z2864 u24 24) u40 40)⟩⟩,⟨⟨Z488,Z4520,Z488,Z488⟩,⟨Z1410,Z5426,Z1410,Z1410⟩,⟨Z2243,Z6416,Z2243,Z2243⟩,⟨Z3232,(R (R Z7673 u24 24) u88 88),Z3232,Z3232⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4684 u60 60) u124 124),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1510 29),(R Z5582 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z6794 u24 24) u88 88),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1024,Z5040,Z1024,Z1024⟩,⟨Z1821,(R Z5748 u120 120),Z1821,Z1821⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7215 u24 24) u88 88),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4184,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,(R Z5174 u120 120),Z1322,Z1322⟩,⟨(R u109 Z2122 109),(R Z5871 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,(R (R Z7575 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z508,Z4551,Z508,Z508⟩,⟨(R Z1439 u60 60),(R (R Z5478 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2299 45),(R (R Z6487 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3273,Z7701,Z3273,Z3273⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4714 u120 120),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1564 29),(R Z5627 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z5077,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1857 104),(R Z5789 u103 103),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2749,Z7326,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u72 72),(R Z4356 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1351,Z5342,Z1351,Z1351⟩,⟨Z2180,(R (R Z6056 u24 24) u88 88),Z2180,Z2180⟩,⟨Z3037,Z7618,Z3037,Z3037⟩⟩,⟨⟨Z547,(R Z4606 u120 120),Z547,Z547⟩,⟨(R u29 Z1468 29),Z5508,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6560,Z2329,Z2329⟩,⟨Z3326,(R Z7779 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4918 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,Z5658,Z1639,Z1639⟩,⟨(R u49 Z2528 49),Z6850,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4079,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),(R Z5107 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1954 104),(R (R Z5824 u103 103) u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2793,Z7491,Z2793,Z2793⟩⟩,⟨⟨(R u1 Z408 1),(R Z4439 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,Z5388,Z1380,Z1380⟩,⟨Z2210,(R (R Z6247 u24 24) u88 88),Z2210,Z2210⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7649 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4635 u103 103) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1490 93),(R Z5559 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6677,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3422⟩,⟨⟨Z933,Z4968,Z933,Z933⟩,⟨Z1712,Z5697,Z1712,Z1712⟩,⟨Z2575,(R (R Z6972 u24 24) u88 88),Z2575,Z2575⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z5011,Z992,Z992⟩,⟨Z1788,(R (R Z5735 u60 60) u124 124),Z1788,Z1788⟩,⟨Z2626,Z7106,Z2626,Z2626⟩⟩,⟨⟨Z183,Z4155,Z183,Z183⟩,⟨(R Z1198 u88 88),Z5147,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2003,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2003,Z2003⟩,⟨(R u49 Z2895 49),(R Z7547 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,Z4534,Z495,Z495⟩,⟨Z1414,Z5442,Z1414,Z1414⟩,⟨Z2249,Z6436,Z2249,Z2249⟩,⟨Z3237,(R (R Z7680 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z671,(R Z4696 u120 120),Z671,Z671⟩,⟨(R u93 Z1530 93),Z5593,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u16 Z2454 16),Z6801,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,(R (R Z5048 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1828,Z5752,Z1828,Z1828⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (R Z7231 u24 24) u88 88) u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z261 8),Z4280,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1329,(R Z5183 u120 120),Z1329,Z1329⟩,⟨Z2150,Z5980,Z2150,Z2150⟩,⟨Z2990,Z7579,Z2990,Z2990⟩⟩,⟨⟨Z512,Z4567,Z512,Z512⟩,⟨Z1445,(R (R Z5491 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u45 Z2312 45),Z6500,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3280,(R Z7734 u108 108),Z3280,Z3280⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z4724 u60 60) u124 124),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1581 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R (R Z6828 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3596⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1095,(R Z5084 u120 120),Z1095,Z1095⟩,⟨(R u45 Z1873 45),(R Z5803 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2768,(R (R (R Z7336 u24 24) u88 88) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z298,Z4363,Z298,Z298⟩,⟨Z1355,(R Z5359 u120 120),Z1355,Z1355⟩,⟨(R Z2185 u108 108),(R (R Z6185 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,(R (R Z7634 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4611 u60 60) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1474 29),Z5527,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z6584,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3337,Z7784,Z3337,Z3337⟩⟩,⟨⟨Z905,Z4946,Z905,Z905⟩,⟨(R Z1655 u80 80),(R (R Z5669 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),(R Z6864 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4091 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,Z5116,Z1146,Z1146⟩,⟨(R u104 Z1961 104),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2807,(R (R Z7501 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z446 65),Z4451,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5400 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2215,Z6260,Z2215,Z2215⟩,⟨Z3180,(R (R Z7654 u24 24) u88 88),Z3180,Z3180⟩⟩,⟨⟨Z581,(R Z4644 u103 103),Z581,Z581⟩,⟨(R u93 Z1497 93),(R Z5564 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3458⟩,⟨⟨Z957,(R (R Z4976 u60 60) u124 124),Z957,Z957⟩,⟨Z1736,Z5701,Z1736,Z1736⟩,⟨(R u49 Z2579 49),(R (R Z6977 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,(R Z5030 u103 103),Z999,Z999⟩,⟨Z1800,(R (R Z5740 u60 60) u124 124),Z1800,Z1800⟩,⟨(R Z2649 u60 60),(R (R (R Z7111 u24 24) u88 88) u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z190 u72 72),Z4167,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5161 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R (R Z5863 u60 60) u120 120) u124 124),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120)⟩,⟨(R u113 Z2933 113),Z7558,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,(R Z4539 u120 120),Z499,Z499⟩,⟨Z1419,Z5457,Z1419,Z1419⟩,⟨Z2260,(R (R Z6456 u24 24) u88 88),Z2260,Z2260⟩,⟨Z3260,(R (R Z7685 u24 24) u88 88),Z3260,Z3260⟩⟩,⟨⟨Z715,Z4702,Z715,Z715⟩,⟨(R u93 Z1534 93),Z5603,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6813,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3852,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),(R Z5052 u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1838,(R Z5767 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R (R Z7236 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z272,Z4326,Z272,Z272⟩,⟨Z1341,(R Z5188 u120 120),Z1341,Z1341⟩,⟨Z2157,Z5996,Z2157,Z2157⟩,⟨(R Z2994 u124 124),Z7596,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z536,Z4584,Z536,Z536⟩,⟨Z1453,(R (R Z5496 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2316 109),Z6520,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3300,Z7740,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z793 16),Z4732,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5646,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2518 113),Z6833,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1118 u24 24),Z5091,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1920 u103 103),(R (R (R Z5811 u60 60) u120 120) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,Z7344,Z2780,Z2780⟩⟩,⟨⟨(R u79 Z340 79),Z4399,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1359,(R Z5369 u120 120),Z1359,Z1359⟩,⟨Z2189,Z6193,Z2189,Z2189⟩,⟨(R Z3049 u124 124),(R (R Z7640 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z565,Z4616,Z565,Z565⟩,⟨(R u29 Z1480 29),Z5540,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2337 45),(R Z6636 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3352,(R Z7828 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z920,Z4953,Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5677 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6872,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4102,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R Z5124 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u104 Z1966 104),(R (R Z5833 u103 103) u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7506 u24 24) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4479,Z459,Z459⟩,⟨Z1396,(R (R Z5409 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2232,Z6288,Z2232,Z2232⟩,⟨Z3195,(R (R Z7658 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z585,(R Z4659 u120 120),Z585,Z585⟩,⟨(R u29 Z1502 29),Z5571,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z6759,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3493⟩,⟨⟨Z962,(R (R Z4988 u60 60) u124 124),Z962,Z962⟩,⟨Z1753,(R (R Z5714 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u49 Z2590 49),(R (R Z6981 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z983,Z5003,Z983,Z983⟩,⟨Z1760,Z5724,Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R Z7002 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z159 8),(R (R Z4112 u60 60) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1173 u24 24),(R (R Z5135 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1989,(R (R Z5844 u60 60) u124 124),Z1989,Z1989⟩,⟨Z2842,(R (R Z7511 u24 24) u88 88),Z2842,Z2842⟩⟩,⟨⟨Z483,(R (R Z4504 u60 60) u124 124),Z483,Z483⟩,⟨Z1407,(R (R Z5416 u60 60) u124 124),Z1407,Z1407⟩,⟨(R Z2239 u108 108),(R (R Z6404 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3207,(R (R (R Z7670 u24 24) u88 88) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R Z612 u80 80),Z4675,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),Z6773,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R Z5035 u103 103),Z1018,Z1018⟩,⟨(R Z1817 u103 103),Z5745,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2654 u60 60),(R Z7153 u108 108),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4179 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z5868,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R (R Z7572 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z504,Z4547,Z504,Z504⟩,⟨Z1430,Z5474,Z1430,Z1430⟩,⟨(R Z2267 u60 60),(R (R Z6480 u24 24) u88 88),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3267,(R Z7698 u108 108),Z3267,Z3267⟩⟩,⟨⟨(R Z722 u77 77),(R (R (R Z4710 u60 60) u120 120) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1554 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z5073,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1851 104),(R Z5785 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2734,Z7314,Z2734,Z2734⟩⟩,⟨⟨Z291,Z4347,Z291,Z291⟩,⟨Z1348,Z5320,Z1348,Z1348⟩,⟨Z2171,Z6020,Z2171,Z2171⟩,⟨Z2999,(R Z7612 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z544 79),Z4599,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1463 u124 124),(R (R (R Z5503 u60 60) u120 120) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2323 109),Z6548,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3314 u120 120),(R Z7776 u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4913 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5654,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6845,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1131,(R Z5098 u120 120),Z1131,Z1131⟩,⟨(R Z1946 u40 40),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2786 u120 120),Z7393,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4427,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1369,Z5380,Z1369,Z1369⟩,⟨Z2199,Z6224,Z2199,Z2199⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7646 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z574,(R Z4630 u103 103),Z574,Z574⟩,⟨(R u93 Z1486 93),Z5550,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6664,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3395⟩,⟨⟨Z930,(R (R Z4963 u60 60) u124 124),Z930,Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5690 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,Z5007,Z988,Z988⟩,⟨Z1765,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z7033,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z177,Z4147,Z177,Z177⟩,⟨(R Z1195 u88 88),Z5143,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2000 u40 40),Z5852,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R Z2865 u24 24) u40 40),(R Z7532 u108 108),(R (R Z2865 u24 24) u40 40),(R (R Z2865 u24 24) u40 40)⟩⟩,⟨⟨Z489,(R Z4523 u103 103),Z489,Z489⟩,⟨Z1411,Z5432,Z1411,Z1411⟩,⟨Z2244,(R Z6424 u108 108),Z2244,Z2244⟩,⟨Z3233,(R (R Z7674 u24 24) u88 88),Z3233,Z3233⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4687,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6796,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,(R (R Z5044 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1822,(R Z5749 u120 120),Z1822,Z1822⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7227 u24 24) u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4187,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1323,(R (R Z5175 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2133,(R (R Z5872 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2979,(R (R Z7576 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z509,Z4552,Z509,Z509⟩,⟨Z1440,(R Z5481 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2301 45),(R (R Z6488 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3274,Z7702,Z3274,Z3274⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4718 u120 120),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1566 29),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z5079,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,(R (R Z5799 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2750,(R (R Z7332 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4358 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1352,Z5345,Z1352,Z1352⟩,⟨Z2182,Z6080,Z2182,Z2182⟩,⟨Z3038,Z7619,Z3038,Z3038⟩⟩,⟨⟨Z548,(R Z4607 u120 120),Z548,Z548⟩,⟨(R u29 Z1470 29),Z5516,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6564,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3331,(R Z7780 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4919,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,(R (R Z5660 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2529 49),Z6851,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),(R Z5111 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1956,Z1956⟩,⟨Z2795,Z7492,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z434 65),(R Z4440 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z5392 u103 103),Z1382,Z1382⟩,⟨Z2211,(R (R Z6248 u24 24) u88 88),Z2211,Z2211⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7650 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z578 16),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1492 93),(R Z5560 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6680,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3427⟩,⟨⟨Z934,(R Z4971 u103 103),Z934,Z934⟩,⟨Z1733,(R Z5698 u120 120),Z1733,Z1733⟩,⟨(R u49 Z2576 49),(R (R Z6973 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,(R (R Z5018 u60 60) u124 124),Z993,Z993⟩,⟨Z1789,Z5736,Z1789,Z1789⟩,⟨Z2628,(R (R Z7107 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z187,Z4156,Z187,Z187⟩,⟨(R Z1199 u88 88),(R (R Z5154 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z2067 104),(R Z5859 u120 120),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2921 113),(R Z7550 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,Z4535,Z496,Z496⟩,⟨Z1415,Z5443,Z1415,Z1415⟩,⟨Z2251,Z6444,Z2251,Z2251⟩,⟨Z3242,(R (R Z7681 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4698 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1531 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2456 u40 40),(R (R Z6806 u24 24) u88 88),(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1035,Z5049,Z1035,Z1035⟩,⟨Z1832,(R (R Z5758 u60 60) u124 124),Z1832,Z1832⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7232 u24 24) u88 88),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4284 u103 103),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1330,(R (R Z5184 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2151,(R (R Z5984 u24 24) u88 88),Z2151,Z2151⟩,⟨Z2991,Z7588,Z2991,Z2991⟩⟩,⟨⟨Z522,(R (R Z4578 u60 60) u124 124),Z522,Z522⟩,⟨Z1447,Z5493,Z1447,Z1447⟩,⟨(R u109 Z2313 109),(R Z6508 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3284,Z7735,Z3284,Z3284⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4726 u60 60) u124 124),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5643 u120 120),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2515 113),Z6829,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,(R (R Z5085 u60 60) u124 124),Z1102,Z1102⟩,⟨(R u109 Z1905 109),(R (R Z5804 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R (R Z7339 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z299 u72 72),Z4367,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1356,(R (R Z5360 u60 60) u124 124),Z1356,Z1356⟩,⟨(R Z2186 u108 108),(R (R Z6187 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3046 u124 124),(R (R (R Z7636 u24 24) u88 88) u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4612 u60 60) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1475 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2334 45),Z6592,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,Z7792,Z3339,Z3339⟩⟩,⟨⟨Z906,Z4947,Z906,Z906⟩,⟨(R (R Z1656 u80 80) u88 88),Z5671,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R Z6866 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4092 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),(R Z5119 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1962 104),(R Z5830 u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2828,(R (R Z7502 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4459 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z5403,Z1393,Z1393⟩,⟨Z2229,(R Z6268 u108 108),Z2229,Z2229⟩,⟨Z3181,(R (R Z7655 u24 24) u88 88),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z582 16),(R Z4647 u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5567,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2382,(R (R Z6736 u24 24) u88 88),Z2382,Z2382⟩,Z3470⟩,⟨⟨Z958,Z4978,Z958,Z958⟩,⟨Z1737,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2587 49),(R (R Z6978 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3767,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1004,(R Z5031 u103 103),Z1004,Z1004⟩,⟨(R Z1812 u103 103),Z5741,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2650 u60 60),(R (R Z7114 u24 24) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z191,Z4170,Z191,Z191⟩,⟨(R u93 Z1286 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z5864 u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u113 Z2934 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z500,(R (R Z4542 u60 60) u124 124),Z500,Z500⟩,⟨Z1421,Z5459,Z1421,Z1421⟩,⟨(R Z2263 u60 60),(R (R Z6460 u24 24) u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3261,(R (R Z7686 u24 24) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4703,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1535 93),(R Z5604 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6815,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3855,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1040 u88 88),(R Z5053 u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1845 104),(R (R Z5771 u60 60) u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2714 113),(R Z7258 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z281,Z4327,Z281,Z281⟩,⟨Z1342,(R Z5189 u120 120),Z1342,Z1342⟩,⟨Z2158,(R Z6004 u108 108),Z2158,Z2158⟩,⟨(R Z2995 u124 124),(R Z7598 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z537 u15 15),Z4587,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1456,(R Z5499 u120 120),Z1456,Z1456⟩,⟨(R u109 Z2318 109),Z6528,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3306,(R Z7749 u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4906,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1592 93),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),Z6839,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1119 u24 24),Z5093,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,(R (R Z5814 u60 60) u124 124),Z1924,Z1924⟩,⟨(R Z2781 u120 120),(R Z7355 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4402,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1360,(R (R Z5370 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2191,Z6196,Z2191,Z2191⟩,⟨(R Z3050 u124 124),(R (R Z7641 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z567,Z4619,Z567,Z567⟩,⟨(R u29 Z1481 29),Z5541,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2338 45),(R Z6640 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3355,(R Z7830 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z921,Z4955,Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5680 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6875,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩⟩,⟨⟨⟨Z139,Z4103,Z139,Z139⟩,⟨(R Z1169 u24 24),Z5125,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1967,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1967,Z1967⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7507 u24 24) u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z472,Z4480,Z472,Z472⟩,⟨Z1401,Z5410,Z1401,Z1401⟩,⟨Z2235,(R (R Z6353 u24 24) u88 88),Z2235,Z2235⟩,⟨Z3197,(R (R Z7659 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z593,(R (R Z4663 u60 60) u124 124),Z593,Z593⟩,⟨(R u29 Z1503 29),(R Z5573 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2393 45),Z6766,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3495⟩,⟨⟨Z967,Z4990,Z967,Z967⟩,⟨Z1754,Z5716,Z1754,Z1754⟩,⟨(R u49 Z2591 49),Z6983,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z984,(R Z5004 u103 103),Z984,Z984⟩,⟨Z1761,(R Z5725 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R Z7017 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z165,Z4115,Z165,Z165⟩,⟨Z1186,Z5138,Z1186,Z1186⟩,⟨Z1996,(R (R (R Z5847 u60 60) u120 120) u124 124),Z1996,Z1996⟩,⟨Z2845,Z7513,Z2845,Z2845⟩⟩,⟨⟨Z485,Z4515,Z485,Z485⟩,⟨Z1408,Z5417,Z1408,Z1408⟩,⟨(R Z2240 u108 108),Z6408,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3208,(R (R (R Z7671 u24 24) u88 88) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4676,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1508 29),Z5580,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6774,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3811,Z35,Z35⟩,⟨Z1019,Z5037,Z1019,Z1019⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨Z2664,(R Z7156 u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4180 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1318,(R Z5171 u103 103),Z1318,Z1318⟩,⟨(R u109 Z2116 109),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2967 u60 60),(R (R Z7573 u24 24) u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z506,Z4548,Z506,Z506⟩,⟨(R Z1436 u60 60),Z5475,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2268 u60 60),(R (R Z6484 u24 24) u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3268,Z7699,Z3268,Z3268⟩⟩,⟨⟨(R u79 Z767 79),(R (R (R Z4711 u60 60) u120 120) u124 124),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1555 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5074,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,(R (R Z5786 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2742,(R (R Z7320 u24 24) u88 88),Z2742,Z2742⟩⟩,⟨⟨Z292,Z4352,Z292,Z292⟩,⟨Z1349,(R Z5323 u120 120),Z1349,Z1349⟩,⟨Z2172,Z6024,Z2172,Z2172⟩,⟨Z3018,(R Z7613 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z545 79),Z4603,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1464 u124 124),(R (R Z5506 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2325 109),Z6552,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7777 u108 108),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4916,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1625 16),Z5656,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2525 49),Z6846,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4067,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,(R (R Z5099 u60 60) u124 124),Z1139,Z1139⟩,⟨(R Z1948 u40 40),(R Z5821 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2787,Z7395,Z2787,Z2787⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4435,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1370,Z5381,Z1370,Z1370⟩,⟨Z2203,Z6244,Z2203,Z2203⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7647 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z575,(R Z4631 u103 103),Z575,Z575⟩,⟨(R u93 Z1488 93),Z5552,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6668,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3413⟩,⟨⟨Z931,Z4964,Z931,Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5694 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6962,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z5008 u120 120),Z989,Z989⟩,⟨Z1770,(R Z5731 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2616 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z181,Z4148,Z181,Z181⟩,⟨(R Z1196 u88 88),(R Z5144 u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2001 u40 40),(R Z5853 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2866 u24 24) u40 40),Z7533,(R (R Z2866 u24 24) u40 40),(R (R Z2866 u24 24) u40 40)⟩⟩,⟨⟨Z491,(R Z4524 u103 103),Z491,Z491⟩,⟨Z1412,Z5438,Z1412,Z1412⟩,⟨Z2246,Z6428,Z2246,Z2246⟩,⟨Z3234,(R (R Z7677 u24 24) u88 88),Z3234,Z3234⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4691,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6797,Z2435,Z2435⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z5046,Z1029,Z1029⟩,⟨Z1826,(R (R Z5750 u60 60) u124 124),Z1826,Z1826⟩,⟨(R Z2677 u120 120),(R (R Z7228 u24 24) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z244 u77 77),Z4188,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1327,Z5176,Z1327,Z1327⟩,⟨Z2136,Z5886,Z2136,Z2136⟩,⟨Z2982,(R (R Z7577 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z510,Z4556,Z510,Z510⟩,⟨Z1442,(R Z5483 u103 103),Z1442,Z1442⟩,⟨(R u45 Z2303 45),(R (R Z6492 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3278,(R Z7716 u108 108),Z3278,Z3278⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R Z4722 u60 60) u124 124),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1568 29),(R Z5631 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),(R Z5080 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 Z1863 104),Z5800,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2754,(R (R Z7333 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4359 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1353,(R (R Z5349 u60 60) u124 124),Z1353,Z1353⟩,⟨(R Z2183 u108 108),(R (R Z6124 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3042,Z7621,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z550 79),(R Z4608 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1471 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),(R Z6576 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3333,Z7782,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4920,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5661,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6853,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4087,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),(R (R Z5112 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,(R Z5827 u103 103),Z1957,Z1957⟩,⟨Z2796,(R Z7494 u108 108),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),Z4447,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z5397,Z1383,Z1383⟩,⟨Z2212,Z6252,Z2212,Z2212⟩,⟨Z3158,(R (R Z7651 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z579,(R (R (R Z4639 u60 60) u103 103) u124 124),Z579,Z579⟩,⟨(R u93 Z1493 93),(R Z5561 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6701,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3430⟩,⟨⟨Z936,Z4973,Z936,Z936⟩,⟨Z1734,(R (R Z5699 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2577 49),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z997,Z5023,Z997,Z997⟩,⟨Z1791,Z5737,Z1791,Z1791⟩,⟨Z2644,(R (R Z7108 u24 24) u88 88),Z2644,Z2644⟩⟩,⟨⟨(R Z188 u72 72),(R Z4159 u103 103),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1200,Z5156,Z1200,Z1200⟩,⟨(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R Z5860 u60 60) u124 124),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120)⟩,⟨(R u113 Z2927 113),Z7552,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,Z4536,Z497,Z497⟩,⟨Z1416,Z5449,Z1416,Z1416⟩,⟨Z2253,Z6448,Z2253,Z2253⟩,⟨Z3258,(R (R Z7683 u24 24) u88 88),Z3258,Z3258⟩⟩,⟨⟨Z696,(R (R Z4699 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1532 93),Z5599,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u104 Z2469 104),Z6807,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),Z5050,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1833,(R (R Z5764 u103 103) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R (R Z7234 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4302 u60 60) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1335,Z5185,Z1335,Z1335⟩,⟨Z2152,Z5988,Z2152,Z2152⟩,⟨Z2992,Z7592,Z2992,Z2992⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z4579 u60 60) u124 124),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1450,Z5494,Z1450,Z1450⟩,⟨(R u109 Z2314 109),Z6512,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3293,Z7736,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z4727 u60 60) u124 124),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1583 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),Z6830,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,Z5087,Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R Z5807 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,(R (R Z7341 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z300,Z4368,Z300,Z300⟩,⟨Z1357,(R Z5365 u103 103),Z1357,Z1357⟩,⟨Z2187,(R (R Z6188 u24 24) u88 88),Z2187,Z2187⟩,⟨(R Z3047 u124 124),(R (R Z7637 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4614,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1477 29),Z5535,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z6596,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3341,Z7794,Z3341,Z3341⟩⟩,⟨⟨Z907,(R (R Z4949 u60 60) u124 124),Z907,Z907⟩,⟨(R (R Z1657 u80 80) u88 88),Z5673,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R Z6867 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4095,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨(R u104 Z1963 104),(R Z5831 u103 103),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2831,(R (R Z7503 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z452 65),Z4467,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R (R Z5405 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2230,Z6272,Z2230,Z2230⟩,⟨Z3182,(R (R Z7656 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z583 16),(R Z4648 u103 103),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1500,(R (R Z5569 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z6748,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3488⟩,⟨⟨Z959,Z4980,Z959,Z959⟩,⟨Z1749,(R (R Z5705 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R (R Z6979 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,(R (R Z5032 u103 103) u120 120),Z1005,Z1005⟩,⟨(R Z1813 u103 103),Z5742,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2651,(R (R Z7116 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R Z192 u72 72),Z4172,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u93 Z1287 93),Z5163,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R Z5865 u120 120),Z2083,Z2083⟩,⟨(R u113 Z2939 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z501,(R (R Z4543 u60 60) u124 124),Z501,Z501⟩,⟨Z1424,(R (R Z5461 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2264,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2264,Z2264⟩,⟨Z3263,(R (R Z7687 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4704,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2496 49),Z6817,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3856,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1041 u88 88),(R (R Z5054 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1847,(R (R Z5776 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z7273 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z282,Z4334,Z282,Z282⟩,⟨Z1343,(R (R Z5190 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2159,Z6008,Z2159,Z2159⟩,⟨(R Z2996 u124 124),Z7599,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4591 u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1460,(R (R Z5500 u60 60) u124 124),Z1460,Z1460⟩,⟨(R u109 Z2319 109),Z6533,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7751 u108 108),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4907,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5650 u60 60) u124 124),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2521 113),(R Z6841 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1121 u24 24),Z5095,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1941,(R (R Z5815 u60 60) u124 124),Z1941,Z1941⟩,⟨(R Z2782 u120 120),(R Z7363 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4411 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1362,Z5372,Z1362,Z1362⟩,⟨Z2194,(R Z6208 u108 108),Z2194,Z2194⟩,⟨Z3051,(R (R Z7642 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨Z569,Z4620,Z569,Z569⟩,⟨(R u29 Z1483 29),(R Z5543 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),(R Z6641 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3357,(R Z7832 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z923,(R Z4958 u103 103),Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5681 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6880,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3682⟩⟩,⟨⟨⟨Z141,(R Z4107 u120 120),Z141,Z141⟩,⟨(R Z1170 u24 24),Z5126,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1968,(R (R (R Z5836 u60 60) u103 103) u124 124),Z1968,Z1968⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7508 u24 24) u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z475,Z4492,Z475,Z475⟩,⟨Z1402,Z5411,Z1402,Z1402⟩,⟨(R Z2236 u108 108),(R (R Z6355 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3199,(R (R (R Z7667 u24 24) u88 88) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z594,(R (R Z4664 u60 60) u124 124),Z594,Z594⟩,⟨(R u29 Z1504 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R (R Z6767 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3498⟩,⟨⟨Z968,Z4991,Z968,Z968⟩,⟨Z1755,Z5718,Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z6992,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26105 ok26105)
