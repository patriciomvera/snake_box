import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s30707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 7674737338654227218470) (lf 57349)) (node (lf 59926672416781) (lf 7527055295275178770462) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 1117024657037197390) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503521126143398363182) (lf 9076437670186895654920) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11476787339) (lf 954868685058244672) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849709) (lf 109962706092076) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 1130485979237498892) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104664330421) (lf 6789068428839538032652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801187861) (lf 918829986595848208) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 8264961099116549947444) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 747682760361295894) (lf 2056403) (lf 2056403)) (node (lf 8389533793) (lf 6789077437138304417806) (lf 8389533793) (lf 8389533793))) (node (node (lf 15033958558) (lf 918821190502694940) (lf 15033958558) (lf 15033958558)) (node (lf 12953559213) (lf 109964048269376) (lf 12953559213) (lf 12953559213)) (node (lf 7449944167) (lf 138001058168888) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 9003074038853966594068) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 116559171977232) (lf 1098975073887125552) (lf 1409359877)) (node (lf 130304812884109) (lf 7822320294045380313118) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124504285601153036) (lf 123159664394326) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584210993) (lf 8707538817509052563464) (lf 7584210993) (lf 7584210993))) (node (node (lf 94567463469188) (lf 14228414548) (lf 94567463469188) (lf 94567463469188)) (node (lf 16308953267) (lf 8855446056262632734764) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206549) (lf 1130533258238197772) (lf 134705007206549) (lf 134705007206549)) (node (lf 135805995245751) (lf 9002686724887965515788) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532435) (lf 900819985864507408) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543157) (lf 8265060178308352278580) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 1107970730551590934) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 9076536752677232869390) (lf 3178761) (lf 3178761))) (node (node (lf 12148056197) (lf 954862082686615580) (lf 12148056197) (lf 12148056197)) (node (lf 12819292319) (lf 9150666030031676768320) (lf 12819292319) (lf 12819292319)) (node (lf 108807751488355205487820872) (lf 1107994370387132486) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408193) (lf 9002803823975835500566) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 138549404860444) (lf 9076861042636729712710) (lf 1543577607)) (node (lf 91276186993368266130636814) (lf 9150548917749667250206) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028331806791) (lf 1130480481410842632) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507124990160) (lf 8781442887394336833544) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 783713206178758790) (lf 5234720784) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 8855256906177794457646) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 891797947900542990) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440295481) (lf 792710507210866700) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825377289) (lf 1008916274136809488) (lf 3825377289) (lf 3825377289)) (node (lf 499755) (lf 131953475846196) (lf 499755) (lf 499755)) (node (lf 15101305041) (lf 792724804284579878) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 8781587005880947834894) (lf 3375389) (lf 3375389))) (node (node (lf 127005875364007) (lf 954875276826345500) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295834757) (lf 116561655005256) (lf 14295834757) (lf 14295834757)) (node (lf 62129722466349) (lf 1071986464089030764) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359055) (lf 6494001601647080685604) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 1116987276527599660) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622125) (lf 9150395803058917769260) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434513) (lf 85221278810120) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867061) (lf 9076861008551869251592) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035244958226898321416) (lf 10603446288) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 65424633258023) (lf 1116988373153202222) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900407449786155080) (lf 792718756500865044) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 16712106168) (lf 9076734909961325903884) (lf 16712106168) (lf 16712106168))) (node (node (lf 85837127663780156267462668) (lf 1135023662652096528) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 9150539923744552026166) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 1130512369932877872) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 7674638249566820237332) (lf 3162407) (lf 3162407))) (node (node (lf 101166882275464) (lf 14362001436) (lf 101166882275464) (lf 101166882275464)) (node (lf 127008023060679) (lf 9298113888429124780108) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590605) (lf 6789032397843495747592) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342697) (lf 8781478931584518651940) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3277185) (lf 7305739412282139934768) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 9150368773764572102686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614601) (lf 16912449614) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080995317913796782) (lf 6789068426640514777096) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1155085) (lf 1135012670153392192) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 8265060173910305767468) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 792718755963994124) (lf 16309199059) (lf 16309199059)) (node (lf 9150688575524852891828) (lf 8707529812508821061644) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087049461892) (lf 1008901980485435408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 7896071253637961613364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956932425629850) (lf 828747553654112278) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121098305) (lf 8707538820807587446798) (lf 8121098305) (lf 8121098305))) (node (node (lf 1351843) (lf 963864884028997660) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 963875879145553984) (lf 16980091053) (lf 16980091053)) (node (lf 7449927751) (lf 1130537659237564472) (lf 7449927751) (lf 7449927751)) (node (lf 3391797) (lf 6493992586751244533782) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 138549404860432) (lf 936849884542795832) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 109961766567966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 9150666047623862812768) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722695729) (lf 7674584199774221926408) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 918828891447050372) (lf 1117024659922944112) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 29140480991253) (lf 9150666019036560490540) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667591) (lf 1130537656284774412) (lf 7986667591) (lf 7986667591)) (node (lf 1117028513516011702) (lf 6789140486433576091660) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 819742003734659206) (lf 1135007169977434128) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288719541) (lf 12080234548) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 1130500274499485732) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 7674638246268285353998) (lf 3326217) (lf 3326217))) (node (node (lf 30239724199943) (lf 1135006070465789980) (lf 30239724199943) (lf 30239724199943)) (node (lf 11806208975238779568176) (lf 136352327729216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13282196226605860044872) (lf 1062963871671484496) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3547567) (lf 828744801788035094) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 819744752982736926) (lf 8781713142954398154832) (lf 2617368583)) (node (lf 131403519221927) (lf 9298275992726942973982) (lf 131403519221927) (lf 131403519221927)) (node (lf 100948774286038799349235726) (lf 1130485978969063432) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506990543024) (lf 8781478916191355863048) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 95668115988614) (lf 138546786828304) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025301) (lf 7896071250339426730030) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 137998239596558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131113) (lf 7674674273965792755724) (lf 8121131113) (lf 8121131113))) (node (node (lf 1261038683465875464) (lf 112155421147152) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 94905178124558540946620442) (lf 9150449851752004452406) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942181) (lf 1130512369261789222) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 9076861011850404134926) (lf 3490077) (lf 3490077))) (node (node (lf 11208532105) (lf 1117004865827602460) (lf 11208532105) (lf 11208532105)) (node (lf 125358554317000) (lf 117661166649416) (lf 125358554317000) (lf 125358554317000)) (node (lf 110016824881924623227781164) (lf 1108015258624950299) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3244369) (lf 747687705076613156) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 864790095440904244) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 8264961094718503436332) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395921) (lf 1071941932593037320) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104933028083) (lf 6124958620587021942796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035389090457605734408) (lf 900814488306286608) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93696104703966975552176150) (lf 9298113871936450363438) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778315) (lf 1130504671472320532) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 9003074034455920082956) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 1080987063388209168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 8855446061760190873654) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 138000521297968) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 7674674278363839266836) (lf 3309863) (lf 3309863))) (node (node (lf 11745468587) (lf 1135039055815114780) (lf 11745468587) (lf 11745468587)) (node (lf 126457260597382) (lf 8855446073854818779212) (lf 126457260597382) (lf 126457260597382)) (node (lf 9298240007368016167116) (lf 8707493781512778776584) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3482023) (lf 891802893152731172) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 94562496643088) (lf 7674737344151785357360) (lf 1204359)) (node (lf 130303739125925) (lf 9297969747952281223198) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 123159530176596) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 8707529810309797806088) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 15944059559941) (lf 13423108168) (lf 15944059559941) (lf 15944059559941)) (node (lf 1080969475564880044) (lf 963864884029276204) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1089988771796639890) (lf 1130504670935449612) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 66528440148023) (lf 6124994649384040972300) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838659603) (lf 11677319184) (lf 5838659603) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 105565196386356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 936833944711200790) (lf 6510321693) (lf 6510321693)) (node (lf 1729448235124916288) (lf 6493992582353198022670) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 1351717) (lf 11543085084) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 9298113881832055013440) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 108862053875782) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 738672809240461334) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 98966985670684) (lf 1107986671322595384) (lf 10000375941)) (node (lf 26941189349415) (lf 954849988058923038) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432077) (lf 136354475212896) (lf 14027432077) (lf 14027432077)) (node (lf 7584161873) (lf 6789149491433807593480) (lf 7584161873) (lf 7584161873))) (node (node (lf 43432789811215) (lf 16644333688) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864341) (lf 136350985551916) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 698140415144149006) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 8707601870102859120652) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419851398) (lf 1080969471201902608) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 136902151184567) (lf 9298113875234985246772) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054815) (lf 1130512369127571492) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 7305739393590442262542) (lf 3211535) (lf 3211535))) (node (node (lf 10847144912192639614982) (lf 12214255644) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559217) (lf 112163608428616) (lf 12953559217) (lf 12953559217)) (node (lf 15906726091) (lf 1130538760359821392) (lf 15906726091) (lf 15906726091)) (node (lf 3260743) (lf 936831192845123606) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 10940039198) (lf 1108015258624950376) (lf 4765048839)) (node (lf 131403384938639) (lf 7379481350381815316524) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 792718755695558664) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662547) (lf 8707754990291166740488) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 819741997224149008) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 109962840309806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 712777) (lf 1098963530759962638) (lf 712777) (lf 712777)) (node (lf 8121032761) (lf 9002839847275296391180) (lf 8121032761) (lf 8121032761))) (node (node (lf 221195) (lf 1135019264605519888) (lf 221195) (lf 221195)) (node (lf 1548443) (lf 109963377180726) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 137999850209318) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 6125057704176870785044) (lf 3440927) (lf 3440927))) (node (node (lf 12416589989) (lf 136347495546908) (lf 12416589989) (lf 12416589989)) (node (lf 125358554316932) (lf 136352864600136) (lf 125358554316932) (lf 125358554316932)) (node (lf 139104127639725) (lf 1130537662861443182) (lf 139104127639725) (lf 139104127639725)) (node (lf 3318163) (lf 792723701350400036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490004101) (lf 1135006073083625524) (lf 13490004101) (lf 13490004101)) (node (lf 62125695672337) (lf 8855301941074556616748) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 1107970729612066824) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664576181) (lf 7674485122781442850828) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 1008900880973791248) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 9150593962542034059310) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810635) (lf 85222084116500) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 6493920524759159963662) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14966579351) (lf 1135039055815114768) (lf 14966579351) (lf 14966579351)) (node (lf 8389140541) (lf 9298239977124063477814) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 1130534360165761072) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 891794097059708948) (lf 3457325) (lf 3457325))) (node (node (lf 15772016811) (lf 16912449564) (lf 15772016811) (lf 15772016811)) (node (lf 5436416071) (lf 138552156323916) (lf 5436416071) (lf 5436416071)) (node (lf 9298226494919463764140) (lf 6051171642093026263048) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342711) (lf 936838889426518052) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1335443) (lf 109955994902544) (lf 8707800048277673082928) (lf 1335443)) (node (lf 103915728511117) (lf 100066161770526) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 9298276022413756923988) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946225) (lf 6493929528659879837704) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 42334217805837) (lf 13691543628) (lf 42334217805837) (lf 42334217805837)) (node (lf 7717969971) (lf 9150539918246993887276) (lf 7717969971) (lf 7717969971)) (node (lf 14295916693) (lf 1130517865075179532) (lf 14295916693) (lf 14295916693)) (node (lf 136905775538359) (lf 7674521151578461880332) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 30238650327059) (lf 1116991671687872528) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524279136309) (lf 8265042163909842763828) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369933) (lf 1062934734277804054) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 738668411193950222) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044026257412) (lf 11677319196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 8855446067257749012544) (lf 12953575607) (lf 12953575607)) (node (lf 16577781959) (lf 1071965573368102982) (lf 16577781959) (lf 16577781959)) (node (lf 3473723) (lf 7305703369191469744150) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1220741) (lf 10939383836) (lf 9002947965552190685254) (lf 1220741)) (node (lf 61026184060943) (lf 10603839518) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738445) (lf 138554572243056) (lf 14832738445) (lf 14832738445)) (node (lf 132507192107217) (lf 6789194527430081380360) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 81605370651179753903570950) (lf 95660598853648) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93091568025198314593222676) (lf 7084369475098456277038) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976533143) (lf 1130494775464869902) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440393785) (lf 8707610877302113878028) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 188437) (lf 918844280247222288) (lf 188437) (lf 188437)) (node (lf 16711622837) (lf 9150593965840568942644) (lf 16711622837) (lf 16711622837)) (node (lf 14967038111) (lf 1062939682415673380) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 7674737325460087685134) (lf 3408145) (lf 3408145))) (node (node (lf 15503581351) (lf 12885426204) (lf 15503581351) (lf 15503581351)) (node (lf 14295867593) (lf 13422411848) (lf 14295867593) (lf 14295867593)) (node (lf 9224444023324234301610) (lf 138004682096744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391821) (lf 1062931982680129558) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355786375) (lf 918828892922937388) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 95669054717996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434569) (lf 891797947497889800) (lf 62127843434569) (lf 62127843434569)) (node (lf 16309182643) (lf 9076734907762302648328) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175837705) (lf 954849988058529808) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 954858784151945262) (lf 1499191) (lf 1499191)) (node (lf 991317) (lf 738675560972320788) (lf 991317) (lf 991317)) (node (lf 16712122612) (lf 8707754992490189996044) (lf 16712122612) (lf 16712122612))) (node (node (lf 10478020865789331144716) (lf 136347495546896) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 1080963973643878454) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1130534359494672422) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 738671709728833556) (lf 3195173) (lf 3195173))) (node (node (lf 828759099600830600) (lf 1117009263874179100) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821735768226848834) (lf 13690847308) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507057823917) (lf 5460866824533992112136) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211625) (lf 7305739405685070168100) (lf 3211625) (lf 3211625)))) (node (node (node (lf 80396297311661228071944203) (lf 1116992774085738550) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11216124835161333678096) (lf 7527172396562072010796) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461164236816) (lf 698139315498287116) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 136905641205973) (lf 9002650696090946486284) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46731190509587) (lf 11543085072) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 9298276001523035996206) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 1130534358286712852) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 8781316789903305113614) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15101075615) (lf 16912449552) (lf 15101075615) (lf 15101075615)) (node (lf 4094009373) (lf 138550679928886) (lf 4094009373) (lf 4094009373)) (node (lf 2007269) (lf 1130538758212337712) (lf 2007269) (lf 2007269)) (node (lf 3457327) (lf 1062930883168501780) (lf 3457327) (lf 3457327))) (node (node (lf 26941055131685) (lf 8855211861385427648542) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528713) (lf 1117010363385823310) (lf 4899528713) (lf 4899528713)) (node (lf 61030076637231) (lf 7674485120582419595272) (lf 61030076637231) (lf 61030076637231)) (node (lf 3416479) (lf 9076734923155465437220) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 9076734924254977064998) (lf 90117)) (node (lf 33538124849165) (lf 7822203200455068467230) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028745) (lf 16107044942) (lf 7047028745) (lf 7047028745)) (node (lf 132507192090799) (lf 5534689829625983565832) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13624270987) (lf 963875884313002048) (lf 13624270987) (lf 13624270987)) (node (lf 12953460911) (lf 918828887218683948) (lf 12953460911) (lf 12953460911)) (node (lf 131955422757064) (lf 738675560435449868) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298276040563618513108) (lf 7305577262904345001996) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 98966046916740) (lf 95662746484752) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322647) (lf 9150404814656219037748) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728667) (lf 1130494776001740822) (lf 1728667) (lf 1728667)) (node (lf 8389533761) (lf 7305586271203111387150) (lf 8389533761) (lf 8389533761))) (node (node (lf 1835200) (lf 10603446300) (lf 1835200) (lf 1835200)) (node (lf 16980123837) (lf 7896125303430559924288) (lf 16980123837) (lf 16980123837)) (node (lf 7986815079) (lf 1062950677531951160) (lf 7986815079) (lf 7986815079)) (node (lf 3260721) (lf 9076861015148939018260) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483101701) (lf 117658683621392) (lf 1107982273276084272) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 7896107270340352737310) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285802504204) (lf 131955757547606) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129856716849) (lf 8781325793804024987656) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112159649513604) (lf 1135024764781297750) (lf 112159649513604) (lf 112159649513604)) (node (lf 16308920467) (lf 9150593961442522431532) (lf 16308920467) (lf 16308920467)) (node (lf 16443416725) (lf 1071941932861472780) (lf 16443416725) (lf 16443416725)) (node (lf 135805189939383) (lf 9076473701182937939980) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615985488007) (lf 918834384642424848) (lf 100615985488007) (lf 100615985488007)) (node (lf 66524816023605) (lf 112162266251316) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 1130538756467507222) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 7305658328797149446158) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 963869282075574300) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 9298239982621621616704) (lf 12819226783) (lf 12819226783)) (node (lf 13282196226605860044900) (lf 1130538759688732742) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440961) (lf 9076590800270807924758) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 1335324) (lf 1062963868517335120) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 117658348077086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 698136016694919176) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507124990128) (lf 7305739390291907379208) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 86871016292486) (lf 116553869918224) (lf 86871016292486) (lf 86871016292486)) (node (lf 103916265447573) (lf 100067235512366) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 1130512367651176462) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147449) (lf 8707655913298387664908) (lf 8121147449) (lf 8121147449))) (node (node (lf 172041) (lf 1117002666804314128) (lf 172041) (lf 172041)) (node (lf 516147) (lf 136351522422836) (lf 516147) (lf 516147)) (node (lf 123709958095056) (lf 1130500274633703462) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391773) (lf 9002947934765865107470) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707295297670) (lf 963882476215304220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369576581) (lf 8265105225299742343240) (lf 15369576581) (lf 15369576581)) (node (lf 68726792429613) (lf 1130534364192292972) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408207) (lf 6789149506826970382372) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 11544059948) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365777) (lf 9297969755648862617644) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843418185) (lf 137997836943368) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528305913909) (lf 5460875833932270125068) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035389073414974177288) (lf 783720896249823248) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424633159703) (lf 11677581358) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 1130500273425743892) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 1062926485121990668) (lf 1024123) (lf 1024123))) (node (node (lf 1302559) (lf 14227767312) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 9298113876334496874550) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 936845489918836784) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 792714905257377812) (lf 3211559) (lf 3211559))) (node (node (lf 101166882259080) (lf 1135030259721961500) (lf 101166882259080) (lf 101166882259080)) (node (lf 118210990497927) (lf 116561923440716) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127590573) (lf 7305541231908302716936) (lf 139104127590573) (lf 139104127590573)) (node (lf 3244397) (lf 9002839860469435924516) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204357) (lf 109962102112323) (lf 7674674293757002055728) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 95668115193886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399305) (lf 117661971955796) (lf 14027399305) (lf 14027399305)) (node (lf 1080995317913796782) (lf 7305577260705321746440) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 24740152582155) (lf 12886237248) (lf 24740152582155) (lf 24740152582155)) (node (lf 16174686381) (lf 9150503889449974857772) (lf 16174686381) (lf 16174686381)) (node (lf 16309215443) (lf 792710508485935116) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 8781316788803793485836) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 116560313360516) (lf 1080959575597105168) (lf 116560313360516) (lf 116560313360516)) (node (lf 9076653869361651925142) (lf 8265006135112823734324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1130504671606538262) (lf 1810525) (lf 1810525)) (node (lf 8120967233) (lf 8781325797102559870990) (lf 8120967233) (lf 8120967233))) (node (node (lf 1368227) (lf 1008900880973791260) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 1116998268757852224) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 1130538758749208632) (lf 7449927719) (lf 7449927719)) (node (lf 3424565) (lf 6789140491931134230550) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 1335312) (lf 8707800052675719594040) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 8855355976573503766558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480331) (lf 9298240000213807661152) (lf 15906480331) (lf 15906480331)) (node (lf 7584194641) (lf 738665112659066888) (lf 7584194641) (lf 7584194641))) (node (node (lf 112161729912964) (lf 1135039058432458864) (lf 112161729912964) (lf 112161729912964)) (node (lf 64324987412517) (lf 9298239971626505338924) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839052823) (lf 1107970729880502284) (lf 5839052823) (lf 5839052823)) (node (lf 9150697582724241866934) (lf 7305649320498383061004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 963857191810515078) (lf 12214255632) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416639157) (lf 7896161325630509187124) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 828752501791981604) (lf 1826911) (lf 1826911)) (node (lf 3358987) (lf 792711606722494478) (lf 3358987) (lf 3358987))) (node (node (lf 10846928735012479320070) (lf 12080021532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575609) (lf 138551351017536) (lf 12953575609) (lf 12953575609)) (node (lf 13282196226605860028488) (lf 1130533262801600592) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162439) (lf 9076626829067826954262) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764852231) (lf 900809546275553310) (lf 9076861048134287851600) (lf 4764852231)) (node (lf 131403519221903) (lf 136350046027806) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 738675560167014408) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 9002839845076273135624) (lf 1990771) (lf 1990771))) (node (node (lf 783713206178758790) (lf 229392) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915996881045) (lf 8855301942174068244526) (lf 103915996881045) (lf 103915996881045)) (node (lf 712789) (lf 1062934733740933134) (lf 712789) (lf 712789)) (node (lf 66528306077753) (lf 828739304229896204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 1008918473160097808) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 105565330604086) (lf 1564861) (lf 1564861)) (node (lf 876647) (lf 936839992360697894) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 6493929535256949604372) (lf 3522845) (lf 3522845))) (node (node (lf 12416589991) (lf 1135019264605519900) (lf 12416589991) (lf 12416589991)) (node (lf 116561924391044) (lf 9150593976835685220424) (lf 116561924391044) (lf 116561924391044)) (node (lf 139104396091627) (lf 1108015261108060268) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293521) (lf 6789194542823244169252) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4899086345) (lf 1008905279020367907) (lf 4899086345) (lf 4899086345)) (node (lf 62125695688721) (lf 100067101294636) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 1130534357481406472) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905641320661) (lf 6493893502061884063756) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659219) (lf 918828887084204048) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 116559910174766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007691) (lf 891797948303196180) (lf 1007691) (lf 1007691)) (node (lf 2072701) (lf 9076861010750892507148) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399822) (lf 1117015860944044048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 9150593966940080570422) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 1062946279485440048) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 8781478922788425629716) (lf 3326247) (lf 3326247))) (node (node (lf 11611234443) (lf 16107044892) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789254) (lf 123158993305676) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9298240007368016167084) (lf 9076428662987640897544) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277173) (lf 8707755005684329529380) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335431) (lf 95668450738192) (lf 891809490222497840) (lf 1335431)) (node (lf 130303739125901) (lf 98966650126366) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 9150666041026793046100) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 8781316786604770230280) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 112161125417036) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 1008900880974069804) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 891797947766325260) (lf 1744981) (lf 1744981)) (node (lf 13798705064518622167094) (lf 6493929530858903093260) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 3691241495) (lf 819754091852234768) (lf 3691241495) (lf 3691241495)) (node (lf 1515577) (lf 7527172400960118521908) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 1130517865746268182) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 6789140487533087719438) (lf 3162371) (lf 3162371))) (node (node (lf 10773348927599370608674) (lf 963865983540641820) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4228309039) (lf 116561118134336) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 138001997692998) (lf 16577847527) (lf 16577847527)) (node (lf 3506487) (lf 6789149499130388987926) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074117765) (lf 100066497314844) (lf 9076861034940148318264) (lf 11074117765)) (node (lf 26941189349391) (lf 963857187447881758) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301325) (lf 138553498501216) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161841) (lf 7305658325498614562824) (lf 7584161841) (lf 7584161841))) (node (node (lf 43433863553039) (lf 16912769148) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987297813) (lf 138550008840236) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1130485979371716622) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147509) (lf 6494001588452941152268) (lf 8121147509) (lf 8121147509))) (node (node (lf 7896026205551422750854) (lf 1116998268757737488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 116560312827956) (lf 16711622839) (lf 16711622839)) (node (lf 6375989279) (lf 936838892849070116) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 7674674275065304383502) (lf 3244303) (lf 3244303))) (node (node (lf 88859811120685952352403462) (lf 954868679756480540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953526449) (lf 963880277192065096) (lf 12953526449) (lf 12953526449)) (node (lf 15906726059) (lf 129752774836328) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 8707800033984021921814) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 783720904101576748) (lf 1108019656671527016) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 7895990184446622285868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412365) (lf 1130500272620437512) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 9076689871766028861448) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854089) (lf 900806791724777488) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424759972) (lf 8265060175009817395246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 991319) (lf 1107970730014720014) (lf 991319) (lf 991319)) (node (lf 991289) (lf 9076626823570268815372) (lf 991289) (lf 991289))) (node (node (lf 1302683) (lf 13690830864) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 8265060179407863906358) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 1062940781927301158) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 6493992585651732906004) (lf 3473695) (lf 3473695))) (node (node (lf 11879620745) (lf 639004) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 138551887888456) (lf 1630279) (lf 1630279)) (node (lf 130307900154029) (lf 1130538762373087342) (lf 130307900154029) (lf 130307900154029)) (node (lf 3514795) (lf 8781442902787499622436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109960357789828) (lf 12080930868) (lf 109960357789828) (lf 109960357789828)) (node (lf 62126769446929) (lf 9150449846254446313516) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901283135817486237712) (lf 1130538755527983112) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104933028069) (lf 639588119879991308) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 1080958476085461008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 9298167915131978907694) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 137998642249748) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703804) (lf 6789068429939049660430) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12819095695) (lf 16107044880) (lf 12819095695) (lf 12819095695)) (node (lf 4094074925) (lf 131953610063926) (lf 4094074925) (lf 4094074925)) (node (lf 16443613413) (lf 1098975076504469552) (lf 16443613413) (lf 16443613413)) (node (lf 3506477) (lf 936830093333495828) (lf 3506477) (lf 3506477))) (node (node (lf 15771984011) (lf 6715389548831227346974) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874311) (lf 1080980466318344270) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298240007367613317292) (lf 6493893499862860808200) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3449251) (lf 8707800041680603316260) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 729663413244969092) (lf 109962102112272) (lf 8781587024572645507120) (lf 729663413244969092)) (node (lf 130304007577741) (lf 105563719991326) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249052440094493458444) (lf 136353669906516) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7584211049) (lf 6789077433839769534472) (lf 7584211049) (lf 7584211049))) (node (node (lf 80999653353768227677749252) (lf 117658683621454) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 9298113870836938735660) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319253) (lf 85221547245580) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775440087) (lf 675616916899020812) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47832446984211) (lf 1135006070465789968) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362543159) (lf 9298059832039456702516) (lf 4362543159) (lf 4362543159)) (node (lf 6241755165) (lf 1130533258909286422) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 8707601871202370748430) (lf 3326211) (lf 3326211))) (node (node (lf 12148121765) (lf 864790088797028380) (lf 12148121765) (lf 12148121765)) (node (lf 12953575599) (lf 9150593972437638709312) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 1130534361642156102) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 7674638250666331865110) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1351813) (lf 116559171977244) (lf 9076734941847163109446) (lf 1351813)) (node (lf 25841409253391) (lf 9150539910550412492830) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906480269) (lf 138555109113976) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107185) (lf 7305703361494888349704) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81605370723237347941498886) (lf 98959536390160) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973740181) (lf 7379517380278345973806) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 792718756098211854) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147497) (lf 6789194529629104635916) (lf 8121147497) (lf 8121147497))) (node (node (lf 3825393673) (lf 109956397858832) (lf 3825393673) (lf 3825393673)) (node (lf 16711688377) (lf 9298167918430513791028) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1130533259848810532) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 891790798524825614) (lf 3457297) (lf 3457297))) (node (node (lf 12282290311) (lf 954873077803057180) (lf 12282290311) (lf 12282290311)) (node (lf 15369609417) (lf 8265096218100487585864) (lf 15369609417) (lf 15369609417)) (node (lf 1941613) (lf 134150821412968) (lf 1941613) (lf 1941613)) (node (lf 3457357) (lf 1107967979624923158) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134610055) (lf 94568939372588) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 7379508371979579588652) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523123217) (lf 1130512367248523272) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 1062924286098735112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 963857187447488528) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772698647) (lf 963865983540903982) (lf 31339772698647) (lf 31339772698647)) (node (lf 794697) (lf 1130493676355878932) (lf 794697) (lf 794697)) (node (lf 136905708437688) (lf 9002902897670079692812) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10478164980977407000588) (lf 638992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 12214452278) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 1130538757541249062) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 6789149498030877360148) (lf 3227941) (lf 3227941))) (node (node (lf 101166882275492) (lf 1135023662652096540) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217785703672605851654) (lf 8265096220299510841420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091597) (lf 5534653800828964536328) (lf 139104396091597) (lf 139104396091597)) (node (lf 3228009) (lf 7674674287159932289060) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9597722763) (lf 1135007172595253302) (lf 9597722763) (lf 9597722763)) (node (lf 11216124835161333661712) (lf 900814488709169196) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709085556937) (lf 666609718919331852) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641205941) (lf 5534689831825006821388) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3557007381) (lf 819750793317302288) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418983) (lf 136351119769646) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 1130537656821645332) (lf 2056415) (lf 2056415)) (node (lf 8389599345) (lf 6051207674188580175886) (lf 8389599345) (lf 8389599345))) (node (node (lf 1573022) (lf 774706000279355420) (lf 1573022) (lf 1573022)) (node (lf 8389107757) (lf 900825483825446976) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 891813891691561016) (lf 16443547813) (lf 16443547813)) (node (lf 3506479) (lf 1071938082557460500) (lf 3506479) (lf 3506479))) (node (node (lf 24741897609229) (lf 9297933719155262193694) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 14362001486) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503521126143666995246) (lf 639585920856735752) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3441021) (lf 1071946878650482724) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178881) (lf 1062940778773151782) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 7895990176750040891422) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399367) (lf 1135043453861691470) (lf 14027399367) (lf 14027399367)) (node (lf 132507192058031) (lf 6051198663690790535176) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13624500363) (lf 1080969474624847936) (lf 13624500363) (lf 13624500363)) (node (lf 16174686383) (lf 7822338316140471222316) (lf 16174686383) (lf 16174686383)) (node (lf 131956429430988) (lf 1130493675819008012) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298276040563618513076) (lf 7674512144379207122956) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 116558232961156) (lf 954858784151683088) (lf 116558232961156) (lf 116558232961156)) (node (lf 135801968320663) (lf 100067638165556) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 792718756635082774) (lf 2056395) (lf 2056395)) (node (lf 8389402689) (lf 7674521152677973508110) (lf 8389402689) (lf 8389402689))) (node (node (lf 303139) (lf 900814488306286620) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 9150503900445091135552) (lf 12685058221) (lf 12685058221)) (node (lf 7047274567) (lf 1130533261190987832) (lf 7047274567) (lf 7047274567)) (node (lf 3309873) (lf 9076897043945958047764) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 123156241842192) (lf 9076861030542101807152) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 8265042151815214858270) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432139) (lf 136353804124246) (lf 14027432139) (lf 14027432139)) (node (lf 7584194665) (lf 9076473698983914684424) (lf 7584194665) (lf 7584194665))) (node (node (lf 918828891447050372) (lf 14362632278) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 9298167914032467279916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 1130534357749841932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1117028513516142806) (lf 6125057699778824273932) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 118208171532423) (lf 954863182198259728) (lf 118208171532423) (lf 118208171532423)) (node (lf 8120639541) (lf 1008905279020580916) (lf 8120639541) (lf 8120639541)) (node (lf 14832804045) (lf 747687708499165220) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 6789194530728616263694) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113556504708) (lf 1008905279020367900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 114359612014672) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473729) (lf 7305739397988488773654) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 774708756708950046) (lf 1071971067906293840) (lf 4764803079)) (node (lf 97318524510351) (lf 9298239963929923944478) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028331806735) (lf 1130481580922486792) (lf 61028331806735) (lf 61028331806735)) (node (lf 1085498367919390896) (lf 7674674271766769500168) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 95667109314694) (lf 123151744991248) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 7379562416274619760686) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 936833944174329870) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131113) (lf 9076590794773249785868) (lf 8121131113) (lf 8121131113))) (node (node (lf 466965) (lf 1135017065582231568) (lf 466965) (lf 466965)) (node (lf 516139) (lf 138550545711156) (lf 516139) (lf 516139)) (node (lf 843877) (lf 1130504672680280102) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 9076734911060837531662) (lf 3440925) (lf 3440925))) (node (node (lf 11879637157) (lf 1008918473160097820) (lf 11879637157) (lf 11879637157)) (node (lf 15369674957) (lf 9150548940839411433544) (lf 15369674957) (lf 15369674957)) (node (lf 68726792233005) (lf 1099008061853302892) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457359) (lf 7305658340891777351716) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688749) (lf 98967589650476) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388905489) (lf 1062934733338279944) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 5534662810227242549260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035389090457605750796) (lf 810742494416699408) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93694038668630720082395158) (lf 8265096203806836424750) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761931) (lf 828747553519894548) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 1098955282677825548) (lf 2072827) (lf 2072827))) (node (node (lf 10551816850382935736334) (lf 1117010363385823248) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056347) (lf 9150548930943806783542) (lf 2056347) (lf 2056347)) (node (lf 1089999768121016482) (lf 1130517867491098672) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3227943) (lf 8781442893991406600212) (lf 3227943) (lf 3227943))) (node (node (lf 1400875) (lf 15033171996) (lf 1400875) (lf 1400875)) (node (lf 126458200129735) (lf 9150548943038434689100) (lf 126458200129735) (lf 126458200129735)) (node (lf 130307497500845) (lf 7674476113383164837896) (lf 130307497500845) (lf 130307497500845)) (node (lf 3162479) (lf 9076626836764408348708) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335429) (lf 10938974224) (lf 828759095439196208) (lf 1335429)) (node (lf 97318390292621) (lf 7822230222052832739358) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362699792520) (lf 8855446078252865290324) (lf 114362699792520) (lf 114362699792520)) (node (lf 131957436268718) (lf 7674512142180183867400) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 24740957888523) (lf 109962102161480) (lf 24740957888523) (lf 24740957888523)) (node (lf 132504104607917) (lf 9298077842039919706156) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 1130500272888872972) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 9076464693983683182604) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237015) (lf 1116988373152940048) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 9150449850652492824628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 891797948437413910) (lf 6510321741) (lf 6510321741)) (node (lf 7584096321) (lf 9076473702282449567758) (lf 7584096321) (lf 7584096321))) (node (node (lf 1400995) (lf 1080958476085461020) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 12885540928) (lf 4362592311) (lf 4362592311)) (node (lf 7986798663) (lf 936857584546742342) (lf 7986798663) (lf 7986798663)) (node (lf 3359031) (lf 7305649325995941199894) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 89620801110044) (lf 1062950674377801784) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 9298077834343338311710) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980237) (lf 131956428636256) (lf 13758980237) (lf 13758980237)) (node (lf 7584194609) (lf 8707601867903835865096) (lf 7584194609) (lf 7584194609))) (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 131952938975276) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667543) (lf 1130538755796418572) (lf 7986667543) (lf 7986667543)) (node (lf 1117028512710705334) (lf 7674584201973245181964) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963870386419851410) (lf 954868679756480528) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 136901614297269) (lf 8265096207105371308084) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338079) (lf 1130504672546062372) (lf 6510338079) (lf 6510338079)) (node (lf 3244301) (lf 8707655914397899292686) (lf 3244301) (lf 3244301))) (node (node (lf 10847144912193109418018) (lf 1008906378532012060) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575601) (lf 918844280381472840) (lf 12953575601) (lf 12953575601)) (node (lf 7449976939) (lf 1130534362313244752) (lf 7449976939) (lf 7449976939)) (node (lf 3211591) (lf 7674737329858134196246) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 89620801503262) (lf 1071986461069115496) (lf 2617434119)) (node (lf 96218744414351) (lf 138549069316126) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929432590) (lf 747682759421771784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 7674737322161552801800) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 774706000279355408) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460757) (lf 105564793733166) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510272585) (lf 1071941932995690510) (lf 6510272585) (lf 6510272585)) (node (lf 8121131065) (lf 8707691942095406694412) (lf 8121131065) (lf 8121131065))) (node (node (lf 237595) (lf 1080976068271767568) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 900819986267308086) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 1130517866820010022) (lf 843843) (lf 843843)) (node (lf 3359007) (lf 6789077440436839301140) (lf 3359007) (lf 3359007))) (node (node (lf 11879637129) (lf 13690830876) (lf 11879637129) (lf 11879637129)) (node (lf 125358017413252) (lf 123158724870216) (lf 125358017413252) (lf 125358017413252)) (node (lf 132507057873101) (lf 1108015258960576620) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342673) (lf 7305703376888051138596) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205138888510980100) (lf 1008905279020490804) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416605713) (lf 7379562415175108132908) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 1098963530357309448) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641320629) (lf 6789041407241773760524) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161191059) (lf 94563234840592) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 117659421818926) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 1130512368053829652) (lf 1827037) (lf 1827037)) (node (lf 8389566573) (lf 5534689832924518449166) (lf 8389566573) (lf 8389566573))) (node (node (lf 10671546511) (lf 15033171984) (lf 10671546511) (lf 10671546511)) (node (lf 4362575917) (lf 123157516910646) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 1130533260654116912) (lf 7047258149) (lf 7047258149)) (node (lf 3375405) (lf 9002839851673342902292) (lf 3375405) (lf 3375405))) (node (node (lf 15772000427) (lf 1135043453861691420) (lf 15772000427) (lf 15772000427)) (node (lf 126458200121478) (lf 131955086458956) (lf 126458200121478) (lf 126458200121478)) (node (lf 8855504637150434525356) (lf 5460875831733246869512) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3252619) (lf 8781541981979301953572) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 100066497314832) (lf 9076689893756261417008) (lf 1204363)) (node (lf 97318390243469) (lf 819741998834958366) (lf 97318390243469) (lf 97318390243469)) (node (lf 128656552321162) (lf 9298239993616737894484) (lf 128656552321162) (lf 128656552321162)) (node (lf 62129856946281) (lf 9076464691784659927048) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143965709) (lf 954875282128011340) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 11543363628) (lf 3691421747) (lf 3691421747)) (node (lf 7852433429) (lf 1130512367516958732) (lf 7852433429) (lf 7852433429)) (node (lf 113038991888536552793096246) (lf 6789077436038792790028) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838725143) (lf 98961281417232) (lf 5838725143) (lf 5838725143)) (node (lf 35737953558581) (lf 900818886755680308) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 85222218334230) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 7305649321597894688782) (lf 3195139) (lf 3195139))) (node (node (lf 10773348923200854310916) (lf 1008901980485435420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309023) (lf 9150548936441364922432) (lf 4228309023) (lf 4228309023)) (node (lf 16040911047) (lf 1062958374113345606) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 7305658333195195957270) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 105564055535644) (lf 9076897063737167347768) (lf 1155205)) (node (lf 26941189316623) (lf 1080950779504345118) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 9298276037806919712880) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 8707610875103090622472) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43433863667727) (lf 86863432089616) (lf 43433863667727) (lf 43433863667727)) (node (lf 93089501971846011145191444) (lf 8264952088618760306734) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164759) (lf 738675560569667598) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440393833) (lf 7305658327697637818380) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1543675913) (lf 1135012667535654928) (lf 1543675913) (lf 1543675913)) (node (lf 12953526453) (lf 117659824472116) (lf 12953526453) (lf 12953526453)) (node (lf 15101321431) (lf 1130517866685792292) (lf 15101321431) (lf 15101321431)) (node (lf 3326223) (lf 828740403741523982) (lf 3326223) (lf 3326223))) (node (node (lf 12282355879) (lf 963875879145439260) (lf 12282355879) (lf 12282355879)) (node (lf 869299194305118384) (lf 1008916274136858696) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040943819) (lf 138004547862632) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 9002947939163911618582) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 864785697394393132) (lf 9076870070726705397868) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 8264925065921484406828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434573) (lf 828747552714588168) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880275) (lf 936823496263729160) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 918821190502694928) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 9150503890549486485550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794709) (lf 1130538755930636302) (lf 794709) (lf 794709)) (node (lf 8121032761) (lf 7674737324360576057356) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269907) (lf 117653516173328) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 112162400469046) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 1130533259983028262) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 7305649324896429572116) (lf 3490079) (lf 3490079))) (node (node (lf 12416491657) (lf 1008922871206674460) (lf 12416491657) (lf 12416491657)) (node (lf 47834058006599) (lf 1008918473160114252) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091621) (lf 1130538762775740532) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309923) (lf 9002803831672416895012) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1138699) (lf 864791194952532022) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333678124) (lf 9298023798844391161900) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 101553901350691461298487312) (lf 698136016963354636) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 139104933028053) (lf 8707502790911056789516) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220629) (lf 1116987273641295888) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 123156980039726) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 1062934734143586324) (lf 1810587) (lf 1810587)) (node (lf 1139548161054572732) (lf 7674512145478718750734) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14966579343) (lf 1135043453861691408) (lf 14966579343) (lf 14966579343)) (node (lf 4094074909) (lf 9298276005921082507318) (lf 4094074909) (lf 4094074909)) (node (lf 1941733) (lf 1130537658700693552) (lf 1941733) (lf 1941733)) (node (lf 3359023) (lf 8707800032884510294036) (lf 3359023) (lf 3359023))) (node (node (lf 8633859947400709554314) (lf 7527046288075924013086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 1117009263874179150) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 6789041405042750504968) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 8781587017975575740452) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1089541) (lf 109955995164688) (lf 9076734929752535203888) (lf 1089541)) (node (lf 130304812884133) (lf 7527172388865490616350) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124497688531386380) (lf 138552693194836) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856913489) (lf 7305586267904576503816) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552835723) (lf 138549404860494) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 116559775957036) (lf 12148170899) (lf 12148170899)) (node (lf 16443482325) (lf 137998105378828) (lf 16443482325) (lf 16443482325)) (node (lf 136905775440055) (lf 8707538819708075819020) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832447049751) (lf 12080021520) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023607) (lf 109963242962996) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 1071941933532561430) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 8781388847497343172622) (lf 3482023) (lf 3482023))) (node (node (lf 11611185285) (lf 900818886352863260) (lf 11611185285) (lf 11611185285)) (node (lf 12953575583) (lf 9298167925027583557696) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 1098987171132375110) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 8707655918795945803798) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 117658683621404) (lf 1062958370959196230) (lf 1105927)) (node (lf 34637770711055) (lf 9298113863140357341214) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 129752774959212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507191877809) (lf 7674638242969750470664) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 96217938911371) (lf 100059182235664) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025331) (lf 7896026214343152943150) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 1130500273023090702) (lf 135804116066455) (lf 135804116066455)) (node (lf 991351) (lf 7305703363693911605260) (lf 991351) (lf 991351))) (node (node (lf 188425) (lf 954873077803057168) (lf 188425) (lf 188425)) (node (lf 1116998273120780468) (lf 123157382692916) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 794705) (lf 1071946881670430756) (lf 794705) (lf 794705)) (node (lf 3490065) (lf 9076689875064563744782) (lf 3490065) (lf 3490065))) (node (node (lf 15503646887) (lf 13422362652) (lf 15503646887) (lf 15503646887)) (node (lf 13758963845) (lf 9150539933640156676168) (lf 13758963845) (lf 13758963845)) (node (lf 68727060930637) (lf 135250333057128) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490125) (lf 9076861016248450646038) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208351879) (lf 954857689941966892) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 7822230229749414133804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 936833943771676680) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 1107960283043528712) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398541) (lf 1116979577059786768) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424767508519) (lf 1008901980485697582) (lf 65424767508519) (lf 65424767508519)) (node (lf 991329) (lf 747682760227078164) (lf 991329) (lf 991329)) (node (lf 136905708437688) (lf 9076689873965052117004) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10478164998020038606868) (lf 1080980466318344208) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 8265096208204882935862) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 1130504673351368752) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 6789194534027151147028) (lf 3260709) (lf 3260709))) (node (node (lf 96768164659336) (lf 14227767324) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217821732469624815622) (lf 8855392030659290234956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091565) (lf 6124949611188743929864) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260777) (lf 828752498369429540) (lf 3260777) (lf 3260777)))) (node (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (node (lf 11879702701) (lf 7822320301741961707564) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579145) (lf 1130484879725854732) (lf 132505178579145) (lf 132505178579145)) (node (lf 136905641074869) (lf 6051198665889813790732) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5704491029) (lf 864786790262095888) (lf 5704491029) (lf 5704491029)) (node (lf 135801968418967) (lf 138550143057966) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826971) (lf 1130538756333289492) (lf 1826971) (lf 1826971)) (node (lf 8389599329) (lf 6124994650483552600078) (lf 8389599329) (lf 8389599329))) (node (node (lf 1835166) (lf 783713199668314140) (lf 1835166) (lf 1835166)) (node (lf 8389107741) (lf 7896107289032050409536) (lf 8389107741) (lf 8389107741)) (node (lf 1876133) (lf 1130512370469748792) (lf 1876133) (lf 1876133)) (node (lf 3178801) (lf 1098959680724336660) (lf 3178801) (lf 3178801))) (node (node (lf 26941055082509) (lf 94568603549726) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 1080987063388209230) (lf 7047094345) (lf 7047094345)) (node (lf 110620845065368920025317422) (lf 8781289765007005958152) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473789) (lf 1107975676206317604) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 1106053) (lf 3244417) (lf 9076861025044543668262) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 8855220868584682405918) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512009) (lf 16643981390) (lf 13490512009) (lf 13490512009)) (node (lf 131957436268774) (lf 6493920521460625080328) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7453250302387237781643) (lf 1116998271643877440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607919) (lf 7896125292435443646508) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 747682759690207244) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618382004) (lf 666609717644263436) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 116560313360530) (lf 963865983540641808) (lf 116560313360530) (lf 116560313360530)) (node (lf 7010591510958326464662) (lf 7822284277342989189172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 1130500273559961622) (lf 1663131) (lf 1663131)) (node (lf 8121098337) (lf 675618016410648590) (lf 8121098337) (lf 8121098337))) (node (node (lf 319523) (lf 918828887084204060) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 112163071557696) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 1130534360702631992) (lf 7047274535) (lf 7047274535)) (node (lf 3326257) (lf 6125057705276382412822) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483200005) (lf 136350381572112) (lf 9076689898154307928120) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 9298059819944828796958) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323595) (lf 138552827412566) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722695761) (lf 6493992579054663139336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112161729912970) (lf 15033720928) (lf 112161729912970) (lf 112161729912970)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1098963530625744908) (lf 1761367) (lf 1761367)) (node (lf 1117028513516142774) (lf 6493992581253686394892) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 118209782210711) (lf 1116992771199516688) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120705081) (lf 1116991671688085556) (lf 8120705081) (lf 8120705081)) (node (lf 16980353237) (lf 792723704772952100) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 7305703364793423233038) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 1116991671687872540) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 9298276011418640646208) (lf 4362543153) (lf 4362543153)) (node (lf 13282196222757368004680) (lf 138002668781648) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506497) (lf 7674674279463350894614) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543626759) (lf 810737553727979550) (lf 1107999865462128720) (lf 1543626759)) (node (lf 97318524477583) (lf 131951999451166) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197523471) (lf 698140414741495816) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507124760752) (lf 828737105206640648) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 95668115988618) (lf 136347495137296) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025317) (lf 7822284274044454305838) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553853078) (lf 85221681463310) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 991349) (lf 7305739392490930634764) (lf 991349) (lf 991349))) (node (node (lf 466953) (lf 13422362640) (lf 466953) (lf 466953)) (node (lf 417835) (lf 7896071254737473241142) (lf 417835) (lf 417835)) (node (lf 876645) (lf 891803996086911014) (lf 876645) (lf 876645)) (node (lf 3473693) (lf 1071934784022577166) (lf 3473693) (lf 3473693))) (node (node (lf 12416508069) (lf 1080976068271767580) (lf 12416508069) (lf 12416508069)) (node (lf 14295867525) (lf 9298122893429356281928) (lf 14295867525) (lf 14295867525)) (node (lf 110016382146554406048989228) (lf 1130537662727225452) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3178833) (lf 7674593222366639472676) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7305658333200028598407) (lf 819754099167117364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622097) (lf 7527091331768779194412) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192781) (lf 1130533257969762312) (lf 62128917192781) (lf 62128917192781)) (node (lf 112434528969722038816768052) (lf 6051171644292049518604) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10035389090457605750792) (lf 864785690750451728) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104730989123407855638) (lf 9150539919346505515054) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007709) (lf 828743703551475732) (lf 1007709) (lf 1007709)) (node (lf 2056435) (lf 1107962482066784268) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 14362001424) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150015983770) (lf 117659958689846) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 96767425970224) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 9076590799171296296980) (lf 3260711) (lf 3260711))) (node (node (lf 3154485291) (lf 1117024657037197340) (lf 3154485291) (lf 3154485291)) (node (lf 117661167575174) (lf 117661435084876) (lf 117661167575174) (lf 117661167575174)) (node (lf 139104127393965) (lf 630578721601978376) (lf 139104127393965) (lf 139104127393965)) (node (lf 3285391) (lf 7674737337554715590692) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 94568939094032) (lf 9076626843361478115376) (lf 1138823)) (node (lf 130304007577771) (lf 9150395795362336374814) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 9150593983432754987092) (lf 5302231115) (lf 5302231115)) (node (lf 131957436235950) (lf 666607518621007880) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 42333143932939) (lf 1135017068199903304) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174817457) (lf 112161729380396) (lf 16174817457) (lf 16174817457)) (node (lf 16309182611) (lf 828747552983023628) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 6051207673089068548108) (lf 2023543) (lf 2023543))) (node (node (lf 2080563219) (lf 1135002771930857488) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651826838) (lf 9298023803242437673012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 1130512368188047382) (lf 8389402717) (lf 8389402717)) (node (lf 1729450434148171840) (lf 6125057700878335901710) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 1466531) (lf 1116987273641295900) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 9150539929242110165056) (lf 4362592303) (lf 4362592303)) (node (lf 7986798631) (lf 1130517868967493702) (lf 7986798631) (lf 7986798631)) (node (lf 3408183) (lf 7674584207470803320854) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122437) (lf 94568939094044) (lf 1098979471933636664) (lf 1122437)) (node (lf 1433647) (lf 112160789856286) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 9298276029010826690656) (lf 15906513101) (lf 15906513101)) (node (lf 62129722499121) (lf 9076536749378697986056) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 25840603766799) (lf 1135043456478969976) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 9298276000423524368428) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 698139315632504846) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 738667311682322444) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870385950048390) (lf 1008911876090232848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526455) (lf 9150539922645040398388) (lf 12953526455) (lf 12953526455)) (node (lf 6376054863) (lf 891802896575283236) (lf 6376054863) (lf 6376054863)) (node (lf 3162383) (lf 8781442890692871716878) (lf 3162383) (lf 3162383))) (node (node (lf 10847144907794593103878) (lf 1116992771199516700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953559225) (lf 7822338331533634011208) (lf 12953559225) (lf 12953559225)) (node (lf 16040960235) (lf 1130537660848177232) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 9076689879462610255894) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764917767) (lf 1080953531370700830) (lf 1099008059235991656) (lf 4764917767)) (node (lf 131403384971431) (lf 7084333445201925619756) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 1130494775062216712) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 891787499989942280) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 783713199668314128) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322458773) (lf 7527172397661583638574) (lf 134702322458773) (lf 134702322458773)) (node (lf 794711) (lf 1130534357884059662) (lf 794711) (lf 794711)) (node (lf 991337) (lf 8781478918390379118604) (lf 991337) (lf 991337))) (node (node (lf 253979) (lf 1117004865827602448) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 8265042165009354391606) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 91269867831334) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 7674521155976508391444) (lf 3408159) (lf 3408159))) (node (node (lf 12416508041) (lf 131948912164892) (lf 12416508041) (lf 12416508041)) (node (lf 125358554284164) (lf 131954818023496) (lf 125358554284164) (lf 125358554284164)) (node (lf 132507057873069) (lf 1130538762238869612) (lf 132507057873069) (lf 132507057873069)) (node (lf 3277145) (lf 7674638258362913259556) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490004103) (lf 1116991674574110772) (lf 13490004103) (lf 13490004103)) (node (lf 62126769446957) (lf 7896071249239915102252) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843385361) (lf 1130537656016338952) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104664576213) (lf 7305550241306580729868) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 954857684640038928) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 8855446057362144362542) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 936833944576983060) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 6051198666989325418510) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12819095703) (lf 1117024657037197328) (lf 12819095703) (lf 12819095703)) (node (lf 4362575901) (lf 9150666024534118629430) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 1071953478740197424) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 7674737328758622568468) (lf 3391789) (lf 3391789))) (node (node (lf 11745452171) (lf 16643981340) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 136353133035596) (lf 1646665) (lf 1646665)) (node (lf 9298240007368015970476) (lf 5534662808028219293704) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3277175) (lf 9002902910864219226148) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1335435) (lf 105564055535632) (lf 936845486496284720) (lf 1335435)) (node (lf 130304007577765) (lf 8264961087021922041886) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 131955623329876) (lf 1679437) (lf 1679437)) (node (lf 7584211053) (lf 6124994647185017716744) (lf 7584211053) (lf 7584211053))) (node (node (lf 42334217707533) (lf 1135019267223158860) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691405331) (lf 8855392013067104190508) (lf 3691405331) (lf 3691405331)) (node (lf 16443416787) (lf 936833944040112140) (lf 16443416787) (lf 16443416787)) (node (lf 136905775538391) (lf 7305586270103599759372) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838921751) (lf 954862082686615568) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 7822320306140008218676) (lf 3825655861) (lf 3825655861)) (node (lf 6241820701) (lf 137998776467478) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 7674584203072756809742) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927598900822020) (lf 1116988373152940060) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228243487) (lf 117660629778496) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 1130533262130511942) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 6789194535126662774806) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 109962102112284) (lf 936857581124190278) (lf 11074183301)) (node (lf 61026184060967) (lf 1116979577060179998) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906611405) (lf 136355548954736) (lf 15906611405) (lf 15906611405)) (node (lf 7583965233) (lf 9076545756577952743432) (lf 7583965233) (lf 7583965233))) (node (node (lf 81604190059559036492267526) (lf 94560953008144) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 747682759824424974) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147509) (lf 747674510937079820) (lf 8121147509) (lf 8121147509))) (node (node (lf 3825393685) (lf 12885426192) (lf 3825393685) (lf 3825393685)) (node (lf 136902151184565) (lf 8855446060660679245876) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101321375) (lf 90170356203556) (lf 15101321375) (lf 15101321375)) (node (lf 3375377) (lf 8781478919489890746382) (lf 3375377) (lf 3375377))) (node (node (lf 11745419399) (lf 1116998268757737500) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 1080973869248528456) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 130852286480488) (lf 15772246187) (lf 15772246187)) (node (lf 3375437) (lf 9076734915458884042774) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208302727) (lf 900814494413422636) (lf 9076897092324469669996) (lf 11208302727)) (node (lf 8781442908838841073806) (lf 8855220876281263800364) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523155985) (lf 1130504670667014152) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880243) (lf 8707800026287440527368) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398543) (lf 86866653331472) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857884217955877012) (lf 112161863598126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 696393) (lf 698140415546802196) (lf 696393) (lf 696393)) (node (lf 136905775554745) (lf 891789699013197836) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269899) (lf 131948912164880) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 1008906378532208694) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 1071947981182058534) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 7674584206371291693076) (lf 3178789) (lf 3178789))) (node (node (lf 12416589961) (lf 1080980466318344220) (lf 12416589961) (lf 12416589961)) (node (lf 56630687899719) (lf 1080976068271784012) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057823949) (lf 5239505895649074839560) (lf 132507057823949) (lf 132507057823949)) (node (lf 3178857) (lf 9076590807967389319204) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1006739467) (lf 954863187500105782) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914795126800) (lf 105564659515436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298454544) (lf 1130481581190922252) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139104933028021) (lf 8781289767206029213708) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1946329107) (lf 1135001672419213328) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669463) (lf 131953073193006) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 1071941933398343700) (lf 1827027) (lf 1827027)) (node (lf 1139548160517701820) (lf 666610817155891214) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8191210140077751713934) (lf 16643981328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 136351656640566) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 1107982275759226928) (lf 15906676901) (lf 15906676901)) (node (lf 3408175) (lf 8781587009179482718228) (lf 3408175) (lf 3408175))) (node (node (lf 1417261) (lf 7895981169550786134046) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 14227767374) (lf 7047028807) (lf 7047028807)) (node (lf 62129856700463) (lf 7305550239107557474312) (lf 62129856700463) (lf 62129856700463)) (node (lf 3219847) (lf 9002947946860493013028) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 872488965) (lf 10939383824) (lf 1062946276331290672) (lf 872488965)) (node (lf 130303739076749) (lf 900806792127774750) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 9150593984532266614870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913457) (lf 7674521149379438624776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552835717) (lf 1335374) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 117659287601196) (lf 16308936883) (lf 16308936883)) (node (lf 14832803989) (lf 1062934733606715404) (lf 14832803989) (lf 14832803989)) (node (lf 136905775308983) (lf 8781325796003048243212) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985488019) (lf 864791188308672528) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639543) (lf 7822338320538517733428) (lf 8120639543) (lf 8120639543)) (node (lf 15101305045) (lf 1130534358420930582) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 9002749776382260445198) (lf 3514795) (lf 3514795))) (node (node (lf 15369347237) (lf 918833285130780700) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 123158187999296) (lf 12819292335) (lf 12819292335)) (node (lf 1108016365720617126) (lf 1130537660177088582) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375425) (lf 8781442895090918227990) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 136350381572124) (lf 1107994367903989830) (lf 1006706695)) (node (lf 61026049777679) (lf 116558836432926) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806795) (lf 698134917183275016) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507057660081) (lf 792708308187611144) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 96217938911367) (lf 109955994845200) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 8264961095818015064110) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 1130504671069667342) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147497) (lf 7674638245168773726220) (lf 8121147497) (lf 8121147497))) (node (node (lf 466967) (lf 963880277192015888) (lf 466967) (lf 466967)) (node (lf 516157) (lf 9298239976024551850036) (lf 516157) (lf 516157)) (node (lf 15101321425) (lf 1130537657895387172) (lf 15101321425) (lf 15101321425)) (node (lf 3408153) (lf 936826794798612494) (lf 3408153) (lf 3408153))) (node (node (lf 15503515783) (lf 112155421147164) (lf 15503515783) (lf 15503515783)) (node (lf 15369674953) (lf 9298113886230101524552) (lf 15369674953) (lf 15369674953)) (node (lf 68727060930605) (lf 138005219033192) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539277) (lf 9076870023447705403414) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355835527) (lf 1008900885470511148) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 8264952087519248678956) (lf 1450033) (lf 1450033)) (node (lf 53331750412305) (lf 1130517864806744072) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 9003074032256896827400) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44533509398537) (lf 1134993975837704208) (lf 44533509398537) (lf 44533509398537)) (node (lf 30239992635415) (lf 1080959575597367342) (lf 30239992635415) (lf 30239992635415)) (node (lf 991305) (lf 1130494775867523092) (lf 991305) (lf 991305)) (node (lf 16712122552) (lf 8707800028486463782924) (lf 16712122552) (lf 16712122552))) (node (node (lf 10478164998020038606860) (lf 1117009263874179088) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 8855392018564662329398) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 891809493645049904) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 7305703368091958116372) (lf 3309861) (lf 3309861))) (node (node (lf 101166211170440) (lf 1117010363385823260) (lf 101166211170440) (lf 101166211170440)) (node (lf 98531217821735768159698950) (lf 9150539935839179931724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057627309) (lf 6493884492663606050824) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309929) (lf 8707691955289546227748) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13624254603) (lf 900825489529700416) (lf 13624254603) (lf 13624254603)) (node (lf 106114751783085) (lf 9150485875051465343020) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 698140415009931276) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104664461525) (lf 6493920523659648335884) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704687637) (lf 900815587817930768) (lf 5704687637) (lf 5704687637)) (node (lf 105015642742935) (lf 7084369478396991160372) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 738675561106538518) (lf 1728715) (lf 1728715)) (node (lf 8389599297) (lf 6493929531958414721038) (lf 8389599297) (lf 8389599297))) (node (node (lf 15033958558) (lf 819741997224149020) (lf 15033958558) (lf 15033958558)) (node (lf 12953559221) (lf 9150485886046581620800) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 1130517868027969592) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 1107966880113295380) (lf 3211569) (lf 3211569))) (node (node (lf 59926672416805) (lf 6715398556030482104350) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416009) (lf 15033172046) (lf 5436416009) (lf 5436416009)) (node (lf 13503521126143666798638) (lf 9002650693891923230728) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3506557) (lf 9076861023945032040484) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p30707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x473619a817a85770b0c15d8366a39716348c6912d830e44b28e4c16d0185471e2ae801aa38b0edc17184af234646368c687b2a38705b4898443988760f32216c439085a1422258c4b10a11470611780c481030914107808103e946fe2158508a37b01142c643018ca60d9a17dc2fb06020d9a8ddc16d229146e60368147027a050c00e8fdb1f1e3d5c164868ca36f128c1648688a36b01ec062420d806201f410680a0a367061c021912d8b1e44b28d8c5af0bd946be25391ad85b204ba8d5c64f0d4d45f68be85e8a3531cf43a751a783e20d9a8d2c1870b1e0b8c0d851a3830e16440d851a1874e09e28cfc235035d467611780caa3371ecc8c681aea33304f47c75197806202aa2c6c3b70b1a12a41ee51958d9e169a8c9c7b30fa21f7c36785a0a2e745cc3b5519182863d5a10cc219041a0d9a8c7c11707b946363e88768a3071ecc8c185a0a317086c21d80a4a31315a42d351878b261abc8c2c55f0c21460e3e887dea30344243eb517f846e06ba8bec55f0d05131e78b816d0259131626284f7098d42c603290b0a2f7121c26151798c9e15e42b25177806244d28bac2e322c945ce3ce87e10b4545c61d9817aa2df008c00f8eac895f163425783dca2db00c400a807d201e0d9a8b5c171229145a63e88726861f166402c83ea861b0c341aa830ea2cf011c03b8004a20706148815165830e45628b1c18705ba06c488985a8a2c3061c11a81af016e457e3b287338fda1cca8aec00b000e04a28adc007025545662c3804d0361455e32786d70d5504c602f83e8825b04c4008812c8d1b03ac08146878cca19844ec45f38d1a155434345ef8be6154c2f747718fd21dc25c8c6610cc62e428aac5850b4d454e0f38242a2a315f40d2514f89321422304c5af0c11453603d80a083870e841d181c2a2970e7c183514981d604aa8a3c461016617dc7a04bd588c211c42358bd4a28b025c4e251438f3a1f82800c5850b0e40020cac185004a08140ca51418b5e17c289fc07b01811ab6075807b00351aa6354855b0d59406680c901b0c2a405a89ec18b2277166c0e144238736108a89cc51f0a420f423c8c7f30f2144de112822d03d6028a89ac07b014544ce0ab80a2a26301ec061500f8576040a806d00f201944be0c681eb003544560229114a25b0b740d8512b8b2244a61db83daa06b1b2436a9034a24f0edc02883dc8fd71d743f387eaa24b00e408251238316165c2b251218c1a1c82885c3f52215447e1a88508a23b08d4481491ba23a246c32f8916a23b198433189608eb301b43ac87f70e45446e3ed87818fda1e0288cc5a5222f06bc889c60d0fad1f2e3e887ca8efb1fd43be510ba216444c03647c7a2121f1a88ac3b707b601b43d591138fea1c82873c01121cd444620083f318b5443e0f482529b1336241568cfaa21b159437386558caa1422885c3b7030e1d843d581b10d220f720ccc185004a15b40cc43d9876e0f62884c7f50f55441e0c28194a20b015403946518dce19442845103855a15b40138196a2031a0437a40ab81d60412053c0a7001202aa87fc14f072a044c0b450fd829e0e5c05a816aa1f711f432450f98cfe19bc2b2442383d209fc12c441d883a139421150f7973e30b43818c328def14a437b410b850e190a083c1070016042a87ac03907951c5e00287170e2943ce2da8414a047018c25e90a2a01b40343619022a01f1b5435f900ea1e3187c2c085a8a1df15b40ca449d8c7a032224bc497093a1422876c5810c3616a2875c6950a92169a874c16d0256439e00a80c2a1cb0a841b350e385360c2286dc16d21b60302870c0390211437e01c90dd8946042286dc015025527263fa87d6931f23d44e48097131d4366075812ea1af0ec41b350d5831200ec00d50d3890e1422868c575086e0f423f2c7f50fc9433e6678ccd0a11433686287d8a19710141f450c98afa00ec1e650c782da04a400a80c0a18b1fdc3ac50c382da031a860c037059e0422859c16d2165021e0ab8086a17f1f9c3e750bd8b3a095285dc015026542e655886fd156542de1cd83b4a16b1c743a950b38186005409450b18b3a0fa2857c18b038542b61bf83b4a15703bc09450a981d604a2853c1e904fa0962852c1e904b1428e2cc83eca14316741f6509f831616740e1472d8fda1cb23e0c8030f811f8e3f687e2900f1fb4403509d8a46426e1c387c58dca1bda38ec71d0f891dbe3fc876ea1330a0c1da5097870241f284ac78b0fe61d12849c33b0dbd42460a981570185423e139826911fd1fee3c587f30ff542360f48254a11707a42f2819f044942262a886a6a10f156c2af8606a10b15442a98606a107416c3ff50818b261a9a83fc18d031e0d9a83ec1e9045141ee2098508a0f30e3483250778e3a1cec07247438f421cf63fc87428e3f1c7c39e5075870a07a413e819b20e610d4112507383360e1411147898ff21e2240dc81b003541c62148508a0df0dec28e9058a0db16fc104506b83d20e141b35069829a14740ae5067927602d44695065852a0b9a307c579079d18363fa8760819318342ac860e818f031c00780c88ef31fa43bc477590061dd2831c4870949418602980c2a0bf1e7c3a6c8030e991d563e98754a0bb0e14112505b8e3e1d2282cc14d0126057c545c0e5129f1d0c3fc873891eb253c545809511e9253e0498099129d) (ReplayFast.packedGroup 6 0x46f20e1c18b03853f9e0c49150832b15bc0ca4fdb80a244aa37bc6e50ded3f1e29990fc81e70554079465b8dce196a0fac18d03e906960c481a48b731ba42dc46f58dca1bd2379c6e50de51bc637286f0854b063c152417782a605da37cc6e50df13c5e2cc91ea810306340404e2980ca427a397c04b00a23c3a263c431079908b67148fe7098e01447e3804b1e2e1cbc11680551fb642cc7f8c127036a031a7edc72f1c523f9c263804b1e2e2f141164fcf890e12fa250c4a101553e3e153868c9c531cbc203872f045a1f8602a91dc8ed70bdc8ab41b18b0e061c71481b085830b041b3422d8ed63f6a113c227069e08b23b5c72f039e3e3c3978ff11f8e061c2c3804d098e01647ed81d71f9e3fe48ac876b0f3a1f843f89207231e3fd2903d207098d3fe6397804d098e01641718ff90b320fa4903c4070e5d480e2038072a35f16641f44ff587d23fc42cc85951ff23fd435f861f0d2a15242d1518fa31e1cba8ccc05900e53f6e7c7813f1fb5463e25384ad061e3fe27fbc05907d1088611083669eaf040c69ac015014134ce02c87ab8b2a0fa2394c5831c5245d2263d2070e5e131c3948f57028a075c7ed47298e5e1eac7c780551fe23f9c1fb91990b0a34d4699802b01d6463c2b58ff70946042416482cd1fb61fdc8d78ff90fea1f5c181907f0e510c0e181816f0251463e3d58f8f01d61cbc02a8ff11fce0fdc8cc89c98b0a46bc4e49154898f3fc47f383f70b0a3f3c8c791991fe23f3c3d58f8f1fce0fdc0c38585076e131a8c7c7f50fae47ea3d5cff11fce0fdc8cc8139027e1d848e28f571fb615ac7fc91911fed10e62ba84388ec3061c2c283b722aa1f5c3fa87610f56463c0d851998e5e3f1c02b919923d30fbc8ee47498e920d243e9879aa3333f1c9089199039e1cba8ccc72f1eae3f9c7ed813f1f1e03ac8f487b30fa21f7c8cc92031fe148562d78610a3b703ac8ed52118e5e3f1c0e781451fb548260b680c0a2df1e743b547299fe20fdc2c2916f0b261ca28d7c187076e1d843d581b1235e0f72901c58523f547a639780571fe20fdc2c283b707ba16342538ff923b70c1409751bf805644128dcc413087946de1768366a33307347e75117830e43c411b9116a2cf00bc88cc05300e5444e00480c4a1d3061c11b861f2231403e88985a4898f1d843d581b1035e0f7416c8235094e131a7f9c64f0d5d3ab6360912d1c53444c2d34bc580aa43a23e7c6d122a91cbe7148ff108060f6a393c06507d10f6e714900f1f8e010c7f8900f1f8e161c7f991db07b6129c3978fcf1c52481c9088f5722ce3e3c25984bd0972018c7fc91b905b242a45e287dd0fbe1f9c3e887cf0e4e0ecc0b68f171d5a465c24981830a7613828c8c6d7236d403e90491da9fe7476c1ed84a71c523fc47f3840d076e161402283dd0f661f443ef91f702863fdc7ab8ff322aa159c01c91e89fe7050c7ab8ff10d621afc8db8ff8978b00e47f88d351a66169c8c485670ad63fcc7fb84a307a243448df43db8e5e3f3c7148ff123b6481c8cc83db1ff2160c80780eb178a018c0e590d91f8e0b640c3804303621dac3ce87e124052f168078ff107b63fe42c19199240e476c7148fe7081a01142c684a90f662f143e883330fbe43642d391f7000e159c8f48ff6a01f464471443dba332481c8ed872f1f9e38a469a8d3305ee48447ab80eb21b204b40078007007a018c030805b02de3f9c7e38f1707b63ab4807921384320282908c1431c511d0e3a183a8a2cf04f4714514f876e459a248c6510a1203c4248449f893e453a8b7cff10b4e46242b58ff31fee45e42d78729a1da3fd21edc1871fe216141db87290e4e1e743e887b50fc21da41ed91890b5206bc7f98613045e45ba875c58321d5483e0c3823f035d483630d85a4a417061c0d851cf830e161c8e740818b660202904c72f03963f3a8cdc18723b208fc8cd516f8bee3fd42c986089d5b3ab48b79201819a01b289dc06103160c1489d51b98b0e061c0d8876b0f3a43ae3f087f121d51cbe8ed8e292402129c8dc8fe71fe2100c12f8d351a6607740c58065027a3e3c179909f045e050c7ab80eb2152058c0b7816d1e2e00fc069872f00da00748b7801b22da0b0c346472f8e421fd439780b700ea00e400d52078d9e3fc28dccff108060edc2c2804507ba1ecc3d587d10fea051c09e81430fbe1c847ed8f8f1eae03ac8fb8ff7059246e406c8ead240b00c408152038b4e15ac7fb82c921bd4806714825f23b607748c8813d1f1e018417990d8a2ff061c8bf51ff8b0e467a8fec05f07d947ee31985a8a3f3036403651f78ad61b148aa51b78c9e15e48db51f58b6214228f9c065214147c619a8182a2871ca48a185a4a3df450c39451ed8ad218a42d244b1896e12c28f5c063097a0faa8f4c4a3079d479e1f783e8a3cb0e940bd51e38fea1cba8f0c77d04ed47560c391d4a3bf05b409551dd805e01ca3cac8030f2a0d228cfc187233d46668cc8e28a3b73f6c0a38e28a3b316242239128a3970b6c8d1516789560f723fbc05123951cc61c082228e371a7c26247158b2201440c383b700ee08d48b3871b0e321c543ce87d10fee1ed43b4873107ba06cc08e80b6a3af02ec39987ae89ff13fc27c84bea3ab06bc13c877d8efa1d828e9c34f04a547460148072a17742ec06051cf85b606c221cc0350871)) (q (ReplayFast.packedGroup 6 0x3c52250c0b9061e08b425081d7027e3f0a250c04703ae0fbc20384a11fb2110c3ea912b0b123f6c7f291091fc20b642c987d70fda3f8c32786ab0d6248ca250c047239e18343eb84a081730c3c11680b91df63c3c78c84071e2a1cbc0eb8f13080e3c5403783ef0daa1fdc7908627025e03ac31dc1451ddd189e16c8fdb036245842b485931e3616bc31d86068173075c18783ef045a02e47c88f871f16101c7c6912b22121f5c1f784a18daa48ca05cc7c70172075c18783ef045a12847f48fc91fba110c02587f7225616248ac8fdb1ffa1ed47fd82d922de06bc11791868943075c037807107de08b42508fd91f86110c2c2912b1fb6442416c87d7025e00548c586271fbd12861f7822d09423f14221804b0b0a44a436a84908943456425046278ad2189c2d244a180de0fbc11686d509420b643d7812e8943012425047af8daa01c41f7822d002a0554077918b0f5e0b64096893b162b44ac248d109092124ee698816f24251ebe02481b1241615a43b48feb0f6644aa250d20b0c1a12463eb92328173075c18783ef045a1f1c58a83ef127601bc03886d5028a02e47558ea51cfa110c07591ad1fb502e6068807701723f147a884430096161489491490f5e058c90840b9809202e46978d31238a03ac8b5812f05b206c42b3856b0ad23fbc7f584a309420f442158490962b3f647e180b91d5124ee7f48fc901723aba3e5c5af22f11cce3ef92328173012403b80d1088644ac7ed87af05b21ccc096816301711f1e203830e8e6b18c429e84770f961512187c22d0fc21cd4187893b1df6015c8778f15009e073c0e68f191e263c442c28635245a1f5c884914e88e71f1c239493b845a1f8439a830f162a015c87781cf039a2ecc221893b027e3f2a5dac56b0d96169a5d9c13f1fb12c5602b90ef1f1a012c22181cf039a48aa49dc0d712750c3e58a87e11df63c3c39a8f19061e3c44116921f1e2a161c02681db17660374733802900e60044255813907ba3bbc88481030fae0b245da4bb38fc21cd490f8bb31e292ede905918d07b92ed63f68f1e97673bec5a6c4ab127d0fae08b83dc861f2c5478c87e10e6a08b477d8f0f061e3c542c3804d03ae3c4c8e787690f66453a187c04d00b20c3c1f58f211e3a187484581d71e252c5690f87350fc208b458a8b4d08863fa47e29207222e3f34755858723d648643b2860d0f2e1f5c2d4802f2336137423c4b4d969a011c0ed893b01ae3f447e68fc10b0a16247ed912b0faa3f4c16c91091fae1f5c2c991571faa2dee2b586310b492d367c6844323792c5690f87350fc208b40eb9235008e2c542218fed1fd23f147ec8587239e0b6c30687d7169a034423091ff1d552d3649f8921022a0c34469859307420c1c0bb82a10a6e1a944a086b108ba151258ac1d70e6a1f84116893b242e00a4039800f1766045c5a6923707420c1c0bb829b0a6e2c545da8471176e0a3c1458b7b1eae0c847aa8fdb1f853d567ec81371ea948de0bd82890141485e06892171d564894754523583ae08b47c68f911f0e3e2c221912b1fb644243eb831f246718c42a25231927e045c490522f86960c4223ac475017545662c385911fd1440611a91588e6b08b490f910088eb11d439a87cca33300bc8cc522d8daa1512915cf8b1f223e242c286d50c6a48a68949227a30215128decf8700923e348de8f88a44b0b6c7ed522389ee150a2d5c7d70a8b16ac2a285a89fdb11142218feca443128c307521f80b20f9a845c6c12115104e2098086a43b34bc6988508a437482c38c8768a433035c0688ea6a42f035c0688ea7039a3a92908c7330171481e7f48f151f8a3f3488b858723d618343eb91ff8b4a15a421c8feaa3f7161489451eb809247fa8edc587035d1f2e3e587de87d716541f551d98b0a18d489487c708ed3f6e7ed918d1ff1472e370864f0dbd47160a28f54a37b164411a91a3a2a23f6a8cdc41708323fac8c7c575079945b62c286350b521f5c884912907b2012c2548f20a2c744ac2c8823522a1458622184411e39456605d915f035d45463da916f035d445e7e686351fd1442e16c812ca2030ff41f88fe8a1df16741f550e98b1e442a38ac0cf0e29436e0ab916ca18f164c7f950b380924582845c58722c541661bc90589eaf00c47ab50798b0e43a2836c587222d3ab62c391fa9013161c75645898b12466a401c05b218d1fe602d90da8feb016c85947f386f641b23f7c06123b51fb61fb91f68fd300fc8ff47e78086467a3eac051238912be1db84ae8fa701448e547d1830a43ba3e4c6e5220105760a6815c82cb053c0b2416b829e05aa377c6e30ddd064e0c28192832f06140cb415f829a057a0b0c14d02c105660a6815882b705340ad47bd862a41e20b4c14f02d1059e0a781668367061c0d941ab830e06aa1eec3b707b906be0c381ae835b061c0d647a984fa422a1efc3b707bd1d2e3d4874a8f3b1f4c3de47878f3a1e1a39ac79d0e691c663e887188f671f443d947bb8fd21eea39dc7e90e751e2e3f9878a8e271fe438947b98ff21ee203cc80300f11e36401878c8f371f9c40447998fce1fba3cbc7ed0f9100163fa80048a9f1f542a743498f360d22395c79906911c4e3cb834880f31cac03c40058e26001238cc719000944ae2c88051088644a287ec59507c9427e02591d89ff301448d14ff587f2) (ReplayFast.packedGroup 6 0x3ff682880471cc2008c0108fff1f0615f421883d11fc7128c3f6905688e701ec0238e61008a415482885811fc6008c7ff80a3229a105c21882152096409430e844101be11ca7f1c07b1fc6412c21880a29fc7011c730804520aa41442c084411f1a44542b680df1ffe40940e88fe320653e362c0861d08823e327fdc05b23913fbe0a18f829fdb00e491044c7806a131a7f5c58b22fd18061578fea8bff17fc2a586009fb7162c00f80cd1fb53fae2b881969fd30a6c1854fe580b648227f1c07b008e398409d81411f7a3e0c0b68031246d3f860b68fbc9fbf08bc8d14fd99fb23e0a7eec58b008603547edc23f00da44840d74fd9808e050c7304fc9828e40ca7e2c0471cc204ec09a9033058a3e0a7e1c53b03053e4688980729f1b464c8944f1f80923c7a7acc02503fa441a7aac04d05b6482a790c6330b453c7e03b80cf22013c6613b911b0a893c5627684c29df715441f4463ba18a1f642d241cd88864762023c0470c76410478a90511ffe01540e690250b0a0fdc2b6802f1df640cc36a85a703b61f643eb818b218a44248818f8301d601cc205801b20963c6415382af0212128c82b4f198326065c0fe80011dd644a403d84431e913bee2b683f70b0a01540e6902500e6073c80380510816412c31a85ab1df6169278ac63b2082011c8288f1503aa40ca78acf150392401a78ac02d0daa0fdc02a807300a2161402a81cd204a102c82586350b56151477dcf490fae442408d84a707b918ee0178f1f008d01d630f8f18808f011c820805900ea3bac0149202808f3ef431d8f49008e12ac77d900720a2073c0e4858507ee40cc7ff83dd0daa15b478a4efb8956011c0e69025046a41442c883f722a20f7238ac6d5206518ee03a8eeb1f7a1c547ff8efb07de18ec80381cf2066414436a856d080e410402784ab0b0a0f7478ad18122a918ee1f7863b080e410231dc04d00f6014c255859107ba1ed48b7863a9df701d4775805323a1236e25583f107b91c560ea8f1480eb3ef438a8f4900ea236a4a1c02d00e5236e0298efa80eb1c547a483ef00a63ef40e690251286401c09f903303aa3ffc828802503fa15b42c387d10eae431403a87d920821694204863520951c567de81cd204a01dc067871502c6236c8038943839e3c5246dc1cd204a42cc2c390508e2b250c1f781cd204a033c7de840720821314255813f11b640cc0878f210e2a073c8034f21804a07547ff4943839a409406789429e2724fc08a88d292873ef47898f21127e134c09f923112860ccc8194f21a43e41041fb90509e273ef426280591df701cc01581391f0507360e68efa9ddf161c86287d9232907360eb90331dde07347c181d320a23ffc2c391030ada3c4a777c3ef1dde3d2402481cd1f0641441fb8587208201640eb81d320663ffc88187570c1a06bc11f8f198f5641520e6c02b1dde3d2478c8fbd00aa03ac78f9041009601cc1f781cd03ae074c828900720663ffc36a856d13913c7e02a92029e33075c78ac13f20653bbe0e98fff20a215b478a81d720660734803805322ce0fbc20390410daa3bbc02881b10fae0b6c39a8fbd002a272278ac5871df53c4e86287d90da2169a787c40900e53bee0e690069ddf075c0e990331ffe1b542b685a69a6340944b2c24b2369046e30687351ff200548d640758b2201440c383b70c1a442439a8ff907ba01d408d800492ab164402882370882468a39ac59100a2183431dd1c1035d11de128830f8b2e42ba05cc0b900ae11dc18790a11e290c3e39a847701720c3c1f7822d039e073478c8f131e22161431a922d0fae1f7488490bf0f8e18ec77d47c7809e453a31dcf130daa037473383ef0c763c848b684a908be13842498145232e3bba39ac47701721cd477d81cf027e3c4a39ac4770f8e02e40e78f131e323c5436a863b1e4212a436f89648c773c4c3f7863a88ef02e40e7847683eb084c2d981f489230e641da44779e3e11dc025822d088602e418783ef0e6a035c7e88f0f0b0a124489447978096427c11c91d68e6b1cd47ee8477045a110c05c813f1f22255425481451ffa1fbc7ac4735845a11dc221830f07de1b3c39a472f85360b4223bc0b9039e3c7c05c8057061e0fbc11684771eaa165c1f68fe9222e34c42a287db0f021e5c02b859707da3f3406b802f1fb20fbc397822f23411cbe2cb83ed1f9a035c7ec90af238a1cbc29e8479082e028c05380150206041414d838509460b4a397ceab0a7a11e420c92151fd511de78f830f07de08b43e38fe91f9a445c69880d70a8a1f6c3cb8477045a035c3974f8783e215927aad0a11fd93d4625686949e3f073405c447388e644a22fec2390bf93c7625183d083eb01f40fa4f1b86fe1a32787c6d5039e3f2a754c44312a934c67f486d51fb12ece29b8542962b14842a141b3822606ca49dc53b02f91ebe29186f08e5f133c4aa46ab89562552313c59507d9128602691ce81730c3c1f7822d0172128478c8fc91fa216ac2038fe88b5701248b144a1845a0c3c05c86cf07de101c2508f0f1e223c542c386350e5e151483687d70c1a44247fc81af045e0b6478e858d230e3c82250c4a11f823f1431a84430096161491444a189422c547e644a1a3d618d430685aa817302e425081d7027e3f72250c0b903ae0c3c2508f0f1e2601342c391cf0ed21ecc1f78407229e))) (q (q (ReplayFast.packedGroup 6 0x40941258191015a17d46e48dcd034e161c0ef872b0c1a1f5c2d2861307660a42395c5870086476c90582950726090c3bc872a9a63083402f8001008e398406d80df1a623baa7a4c05f0f5504ce0b68132976f03ac2c880471cc2010c106816d23be42a425382d9176d3bbe2af8688847b15b40118587007e1c8c39090c50c1a1f440cb87e923b6482c14a8373047608f43ca876d0411083682890551dd6083480380471cc23d2420190d71ffa034c06a9025209610c405381f7042a3ffc0118eef0fa13ff67fe8fd90072011c7308f49007e01b409e814700463ef481990a11ffd435e7ec856d0ad63ffc838d057059e128c0834ffd841a401c0238e611e9200fc39091690c1a1f7c828858708061fa486b920b204a3ff48389032a1af45a43ef820d200e011c73085870806465282acfd9007208348038f49008e3984828858720aa488482b856b08061b2432291ef0b4d41561069007008e398482885871e920fbc32287210c1a00fc90591690fbe41c482a9032a0e3083480385871fb200e416d86d51f7a169c075856d0ad63ffc82b82cf21b941561069007008e39847a490510b0e1914390860d0fce40948b487df232a3ff62b681d11ffd04462be811088f314f423c420d841a4142329c3670bfb194c15242bfa2d21912106c5fd2082011c7308f49041a4094069803f057d3fbe01a83ca857f00042cb806523ce011c73082bf00da45a43ef80750f9f1b3c2a2407580ea18d4202904a857f00042cb806523ce011c7308023003e3ffc77581c70afa40cc859904b0c6a0afa2fec0471cc20fec2c28f49007e083481280d30bfa1c8488487c71f7a01841ee84a70f9e40cc17990d91fdd1f3e0238e61041a40947a4803f01a60fec2fe91690fbe1b54393c6330a890afe15f85fd808e39840368023028e41c47ff45a98ada3d6217fc57d00760f4215fc6d522d21f7c2a242498b0a0fec01182198ada0b0a106d0510002165c7a480471cc20afc10683ef07f61c9c820420d800209242cb80471cc200fc6e78dcb0c8a3bac0e28fff004601b406a904b0c7a444c7de8061039642bc81982ff05f2050410c8f830522083486b42bf857e07147ff42bf8002165c2b681cb20660afc820806523ce072c81991690fbe16a4309922c8b53000412480c900010afe8b487df008e39841fd87ce8003436c8898fbd057e000477580471cc21f7c8b486451e92016c2d480431ffa401a2d4c0471cc2000477582bf0fbe45a43228f490fae415482885a91ffe44fc2fe9024a27f15b42c0861f0c763d6286dd055057e41442d48fff0ada16049064645803e00fc90045a9a2263ef40238e6120aa16a48038043057e00047758fdb1e921914390860d20a2476c11790c28b53414482a85a90c3e071481245a98c8a45a43ef82bf20aa41442c085a90daa41c2322d1131f7a011c7308645007a010c01f90071e923ff60b680471cc2050c0a38f8320660bcc8544645857e011c73080011dd6007c828905500da033406c8f49204a17f43eb86cf21d917f68898fbd20aa41442c0860d0fea430c16c82472416401a088c03b079d022e1db81850082007c3ec87d70fbe431488491690fa20f74036811101161c5a239c01f0b02036c30e82c3a28601b215fd051008e100c7304001a0a2011c730840320a20afc7ff856d20aa1604161800122d21f7c90642c3808e398401e8041007e3ef48e18f48800300042399041008e398403682c3204a034c7a4807b00be47242a3c13d1f790b0e82882bf1ffe15b40008473208241542c080471cc20b0c825861d01aa16947a487d90fae017c862860d0fa2065c0fb82a71eae3e0c0a08fe1206644fc0e58ffc858711cc82091131f7a42cc2ab80471cc2373c0318143028e3e0c819803101d60ecc081801b02f60b0c0b790da857f00040238e61057e3e0c8a68f49007e151c036814101a640cc0e890248a8f45347a484732082415482885810e4245a432287e50fbe409430f85a50a8e159c2fe90b3088a412a8a6c2bf1f0611cc820805f22623f860238e61026a3f8215fc0471cc200cc239904103120afc7a4805f00f6006c0758fbd008200047e4806d0e42183482880c5045e476c09d900720e3071c8194fc98066062402f807b003603b46e78dcb229a412c89882cb80f6028c0ba843320e10afe019800105960afc81242cb808e398401f905520a2160430f823901a601b439291690f021f7c13b85a503ee15ac7f382cf20ad0afe6e78dcb042a08347ab82cb057e3f141b38fbd075a05bc0bd4645808e398401f905120aa1c8430681c5200e000e11f91da800311cc820905120aa011c7308001003a000c0118fff0afa42cc825861d229e45343228f491f920714803823f0176457c8ed4fc9a0aa41442c080471cc240948809007038e3f22322c57d216601ec05082150c8a255a8a6c0471cc2035406f8f49204a08548a6514f88e641040238e6100463ffc2be90b3209600847c19055088a3d2403d805f21aa446e07591179f7a444e023813d1cc142ce20284c6a14303ac836c2c5020511ce01a84729ffb08bc8ed900688e7011c730804520aa41442c084731e92162484f8447200e1eb43d990c50fbe3ff488a80d3204a07147ff856d032e169c19281cb20653ff682a8f49088e41440238e6100463ff47ff904b0c3a03544ab81c50c89) (ReplayFast.packedGroup 6 0x1864641856f003a441c86287d91936160420185a4a2a300bc2a54cf78472033c13b482f805e00e4634814319ed1df611b858b008609dc3be81ae8a9705540ab90d50a9517268a8916d193d152e417854b06a20d84114815506b2055c00d818b04aa216442f917f22a2172464f515183fa080469c485f90be08e411a8d5690bf141c27e84f50a0632dc11b90ce90b3055c0a980ca905f152c1a88361045205541ac815702a635ac6448d6f1a4e081400d818b04aa35048bf823f019632ea2a5c35106c208a40aa815702a6152c6b58c890fc6349c102801b031615744228d41233606546af87570b22014430681af045e032c42d80b519751f8e0aa815721a917266438c75190608d40ff917e8a9746340aa81570a9607fc1008c830312006a2e3d12100d9152e1a8836104524604283815509ea055c86a801b10b620bc2a591a1087a21644078457012a325a2a5c35106c208a40ab81550036155c8c691810a0e0d6427a83cd087a17242a58c87212245442e38c748b93055c0aa90d51a4a42440ab8155003643541ac9151196a171e11a917e8a97055c0aa801b0aae0f3420b8153108a216c2b0855d06b215bc0ca875b218a1f8c3ec909122a2182c8bf861308fe02d42e485c710be331c2a586fd0b4546368c0815502ae327c6a9801b0312157469c919b1b2a46343b190c50b5236ca8d0c40b03b9466e1f49195880e07728c6c15702a61644028919f035e4674665518182aa055c0c5801aa2ff05540ab8853003545b60ff8c82a2d704540b347c98a4e0e1c3e451638132057a2e6c5cd0bae15928b0c4530a1a02640af8d312225457e29c869f024e130a3d1c7910f45456637485b50a1145460c6818b04a5453e2888dcea29b0484092801aa2370b3c12d511783de0962889c50d1fb143762ea85cb0ac9436e28890d786f2024c0af50c18c7246c285dc1ff057141c62d884148ef314643bc8fe2a0ab0db41309054a0af157c345425b8af6069212bc25b06ae095a82ac1e7041141462dd87c4a09706d418650418a461f12819c665056d40961c187c4a00f13bc2614fff87320d9a777c6f50f8a15cc77785ec8ef71dec1214ffd8e261e3c172477b8eaa1dea0b0cfe3210605827f8c1e704ca08227f1c5c50a321bba7f0c343056d3f66207841e8e3319dc37a454f8e32153a7e4c5d90b9e1592719c3891c653f1633a8f949f7b13e421e4f9587123e0e29186f49c67148c7194f598af20f32775c48709813986207844a9c6717743e24e1da16a112a70bc59907c9373e07d815c8ff71fec15b4dcd86ae08926e5c4e9083d27a62e289e885570e6c12c420b8556082a39fcd3102c1052639f81489a631eec3a34bb78b323fda3fec4150a111de63fe87bb083d1cfe39e873e8ebf088c0f685e88eb3129401c918e8e6706d4129471580c60f9a2a3c73b0ea50106020854700a2013c70b4547808238cc0268e1c8083010402180451f290b2e07590d4841b16440d742039eb203643ac4075845e0b64023c4a70ff100061068001008e398403a803d0082010c0228fbd200e41042cb82511c523fc41f640759fb2011c73082cb208201d41018eeb003e41440008595041a017c8f38f49080a412c698806d22d21cca101c2031ffe00dc0c4820d00be01ec88d801a80eb4144358871504063ffc01b9051059641040008595041a017c8f380471cc2071c0e882c5200e40942c380750fae1f6c3ef860d0f0245a490582d9067a0e943198547003e3bac7f38fc903ee09ea2a3c0470ebe398203ad05104063ffc0e390070b0e074481282cb2082083402f80750a8d1d7e036877901b23baa2a3d05100021654106805f23ce080c7ff80471cc216942b590570946430407585468597011c73082cb00423e0c5db90510b0a011c73083fb059600847c18dcb07ba1f5c306875e976f080c7ff80471cc241441fd8585176d372e1018fff008e398482883fb0b0a1ecc3ef8bb7976e0b147f18106976f080c7ff905120662ed483842cb808e398482883fb0b0a080c7ff82cb0e421834884875f07b92596358854488ef017423b47f982da016c85d475f894e080c7ff820d008e39843fc89651f7a1d7c0e39033028246ec7c1475f841a401c7fc82d9025a43643af4965808e398409d811720663fe40e390068ff3083402e805b200e3ef408b8ff8859708340238e6100da1fe481280d901be3bac82580330596004402d8fbd1f8a04d40818f828597083403d80331b9e372c8e480c31f7a3f847e28f83059603b408147f9841a011c73081d1038a40cc803813b02823ef47c1805b176d080e3fc82028e5715b401187230e42431430687d1032e476c1b981e70e551fe6106805b222d1d7e7f08f828407011c73090510ebe41041fd8585008a08344b28eeb1b921fe480382030eae18348848ff907ba129c08b811b1f791fe60238e61008a0fec6e49025041a000423b8251039640cc09d8fbd1fe21fe26e4c02301b21d642d44965808e0644106896500011d7e0c8820d0002011c02f875f1dd6259603d896503ba09440624779841a017c8898fbd238608323afd05100021654106805f23ce011c730802303221de412f80d90b52078c0ee875f08ee45a4179806d00823ef23bcc001041a011c73090250496031c0b68546840741440238e6100461f440fd820303ee15b40cb8001041a)) (q (ReplayFast.packedGroup 6 0x311c25584fd0a060f4c2608c3f18a20d841a881530da208bc11c8c69019608a4632820113ee02d454840cb8b2e032a368c3df189a1b440db808c8da302340308c47095613f428183d30982024448343df87a602b404681a700ce31442c88c3f00ee024401e919f22021da430684470f661f5c634899307ba16342538c710b2631843f68c6d0ed631543688eac812302441ef87ad019e034c61f47ad87be02343d68c3f18ea016c519c13d18fd28160aa80210eb641b463c47ad87be0244046803d01b2310c02f805d00b631646268c470b2212ac50287b522de1eb2502cc4d0b220f744c9c3f718c11eb60a981af0efb08bc06343df8122023402a805900a61df41ef8c93019e33023becc7f019e32c21efc15302f60d641a884ab076a02340a9817b00ae001c3be83df027233721efc08d000e054c0bd84fd0efa024402980550a060164260835906c2015c12983df027232ba3bec155066a040a1efc15502a6033c11a8a050272044c63c8abd0652040a048c08d007a0d8427e83590a06054c644877d19760334628805500ae01646828d4104a6357c26081870b2212ac048810f940a02cc5194091876e01dc05880af07be264c3d6810f01221c5a3bec05300b61df2875c13d1a090236875808f011a1cb62ba802f08161cb28a8c4071e91450e28384fd09ea140c64981fd243944fe66382351a9d446e0aa8157005e006a875c4fd09ea054c2a1817c99ef110c65a4ce1927222fc04c88e8811b02346708c6102ae05540c5801b007233da85ec6690cb541e603691211fd534ae33486f499c305540ab8ce099ef050c6784cef82aa00dc8364ce1a1aa077266ccc871aae351c3cb8cb692630d441ac83b4905f20bc13488e704ca24c2134c26104d223ca417c8e3105e242a47ec335020d20be13788fc8eb7008c00f8c828e4f00dc88d40cb8c721822046c08f06c205541a88157011a032c86a8223105d032e393840307fa3172046c72708061f8c39383ef011a30fc6348c4b0c3e07f42d4875b0f0233dc62180cb07ee3162065c36106b2055c0a980cb217a04c245bc60d0fd121662ca8606905f15d441748118abe17c2124c0450491202e02890788f2f01dc06784470f2d1c9e046815502ae1c9c61f90d5189616a489f90c518d21f64367815702aa4354625856d0a8a455431a8c5910223172393c6cf011a023c1b0815506a2055c86a82230e4e320c2b6802310161f648628197054e04f40a18c7f18f2212e01c868c9017055c0aa90d5190615b42a290f122aa18d46518c931022325a393c80b0b524314393480b81b2055c0aa90d50aea202c8b487df0a8a43c431a8d3d045a20be21790c09017007c0aa815300da051c09e80431a5633fc4178d248ec343343bf4757808a0f72393c7d90e4d1ca62d79122811b02341a8835902a60ed40bd408d9ace023c0aa8153011a04ac09482d905e60bdc6a08d770e5233643ab86bf0362010c45b47299aee1afc2c384a702aa055c0a98cef00360624693856d036243ac024916f197646740d6408d82aa055c42c808d0036062c6a0408d9a0a01346b38587011e21646778c8906c205541a8815721aa006c1118d27004a15b43948d77011a04f409c8c5119c2101c8c88d5f1ae61b243b0408d809a061c0a9880b106e215c425808d021e044c90d4cef87de0ff46b18ceb8aea1cb266cc403116f00bc62847298d7e1ca242ccd050efa00ac09c8ce08efb1df4682477f8b061afc2d3477d827a31423abc56d0076349a396c42f0799172633a86f48a9705540ab91c68a7b15642f842c382a604aa047c54b011e00bc628803902863382047c54b011e0b0a20cd09119950b0e0178c650072026e0a18cf4811f152c017854b0efa023c04d82c30f56316466c856f032a43143ec8c610c5216141fb85a48587152c047809b05860fbc66c856f080a318462c86290b0a18ec0ca42c384020d441b082290a0e13f427a843d18ba10642a1853d1511026e0178c3e811f1df42a5808f0586324c2ca85c92196026a2e4c037028631e204dc08f192e037c317854b003a054c2e48c830ade026c3ad878123ca09ea161c08f0a96424463a801d01a603dc64d409b8b92441c641408f8efa152c00e80d9011e1dfc04d80f72122331a07bc0450c5215a41fd85850585026e02283b701b2080400e807710b200ec01c8d3719e206140ca87570eb6001439680f701352166314856907f616148a186448eff204406c82011b2218a445b87630efe09dc117803919d6216466091eb1a8e04d40a08597215e34341798d7a916f141c0aa84fd09ea140c0ab90c5032a435490e48118b2a432a047c0d90402152c1a883610452141c27a843d22a210646d2803b0c5208b40c285a90eae1d6c3c08277045e2164662803f003a23ac45b88110832023c01c800501ee33ba8a8c0d904020d441b082290a0e13d421e88ea99b300ec0178c4a8efb0d841ac877d21220962417c2f302511df62a587e30b9220bc30c915122da45fc62580d919b21df46924cd98fc645448bf916d189603642a5882f0c3200748c090af1896078c1798cff026a00e466c51818afe16746978d37008a15a41fd82c2a2ff45b48a8854b0fc620bc30c85c902ae054c0ca875b0f0233dc8bf80c1188545fe8b687e301b217241a88361045223e28b6d1510a961f8c41785c9187e) (ReplayFast.packedGroup 6 0x1e040128577000e054c3d684fd09ea054c13d83a50a8605fa11fc06d0c8a281211ec08d00be01940318013004a350465d8d67191234146b18587003e10047ee86451ade1c848b485af0b2a18343ef91751aee45e45bd8d72842b10bc86441b39a9608d46624185843610d40534119886a44ca07cc5930c15026e0158104811f0fbc036408b845e06ca012c08f1b5206140478da9004a102c632809b011634e401d808f1b5200942058c6502aa051c08182c51b05022e07c8cf50072023c6d480250816319400f80f919ea36cc2b684051b2a16141f781191b8a1fb43ec808b218a34647c78196823303e467a81550946041207cc08f1b520094205814318c9009607c8025042a346402a80630231085607c802507d601646ca83f71b6506160a58c9e823336541fc8c6481f300940c280651b2a0edc0308d1900ba332c07c8c65007a023c6d481530296327c00f80cd0c8a01dc46988190e4606ec38b81191241061607c8c65004a0614665805b0a9906166a980f918ca054c012803d011e36a40c28d1900c636542c8814b193e007c0668645222a234c39080b5036718340d74185830a354a0c3c01f0c8a01dc002c0050e41061607c8c65004a00f40478da902a6052c64f801f019a191403b872120ce001207cc153004a00f427e850300a6015c02c80551996354c6ca8d190982164425587c7127e288c3da80af22de06ca012c0f918ca009403940f98832055c0aa80250036062c6a98187193e36cc1b08359015a033440d83fb1b2a1eac6e0825d047e204a012c187193e055c0aa90d51a7236cc017803918ca33d410a83c72122332c201803f019a01dc01281850c8a207445f893d0e4603e438b4215805e31941b0818706a2055c0aa90d50456327c6d99091199603342018ce0830f023c6d4814b806a10c489940b786c20d440ab80a3014e00cc112408f82aa055c0478c9f030e332c01a823d1b2a110c10a80b70036180444640b79b66052c02a8d1900ae354c05b8187199608f46ca844307e648940eb8d82842b052c10a806f223508561f78187199608f46ca8443009636cc2c291290f6a45bc0a9818b103e21346a980af035d02de0478c9f016e0d841a88214847b023c64f80350296101c02c854b07d1052e632814b080236ca0a5c08f193e00d4239824b1aa631940c38ccb007e035405b8d39004630f40a5806d047a36ca239cc651b2a0fd40c38ccb0886035405b8d39004644542c28db2849705540ab818b00ca006a123c0290145061e0c3909100ba354c1238d6b02a611cc12580c688e736542c880512122014c63283f502a637042208fdf018d061e0478c9f048e35ac0c3815702a6017c13e80c0848f02dc0478c9f06c20d4412f8215844a061e0ab8035014102de0aa815721aa023c64f803302ae02dc68c81870b5102de1238d95016e354c0478c9f06c20d642398ccb088608546b5825301ae447210ac03302ae08522d4cd6b042b0854050447380a60fae09e8c64830f091c6ca8187016e354c02d85ab1995091e031805f00b2319401e8ccb01aa34640c380b71aa6023c64f80331b6604ec6c181d11ad608d43f486350eca1da43c0916904ee01b40fb80211fce0b1467a41878d561f8c02c86011b2902de3f1805700c2319468c81c70b51023e04480b71996216c0c3808f1aa5061e6d9818718ca036c00f804300da1c84884860d048e02dc665815502ae161c90590d500be016c6ca83eb1a31091e0c38c65003e036c05b8c3d029634e46d984010ada091c6a9804308e601b46e4872a848f02dc6658089011f055c0a9805d011e091c060485b830e1aae1ff8c648a0f010c0364187816e30fc66540b7889e141c27a8089087a02dc63281870886365402c802f2236101c2ab83cc830f02dc63280d109fa140c0c3805900aa365468c84c10d5518061f98db2830f02dc632844f0a0e13d4044843d01120d840aa835102ae446c86a8839112608ac04c885a816f0344227850709ea022421e836106a202dc0c3808d045201944768d948a9b04f468c4187830e360c05b801f02aa0ffc0e286451a7236cc391856d218a065c3009103054e371486f8cf4830f072c05bc3ff0c8a448403b80d1007e354c05b8d19003e19143908005046a35ac0c391651b65061e00f82db1b0636cc0e88d390c623aa205bcd53007e0ffc3228721030e183490582d9016d061e2c38db2816f1c84884815502a644ac6ca8063025100160c391e30c1a06bc0d580b70a9a04640024ea98802161c10c48ed888623b2625c5690b4930fe0299090952304f468e49f79ace0fec6af4993888a110c6cc48f58f420ea2476c8c111da02644a448c791ea231a0e6c3f303991dae0a9817a8da3054c0be45a98276360a1efc23723c23faa065c08d0196310c0488c3f07be08bc36843df988601746288c6103c2310c02e8c4d007a017c62c8591035e1d943c083df18ca1d8c86285a9189615dc00381530ed61eb60fb91cd03491dae621805d189a00f402f8c590b2206bc3b287810c6609da368c153018d032e04680cb18b231440328c4d046a0d64056836104a630fc048803d02a631842c391eb0eca1e041ef8c650da247948ea46d18c26187c63485950c110f7e100862904ed032e1e98091011a13f428183df189a018462384c10956032c7548c5c819702341ef8c4d00c2)))) (q (q (q (ReplayFast.packedGroup 6 0x435a21bc51b086d182e30485650dce0a7c835460983721814846460182d6151c07345fb8a6204540b445e784e241622e3c39f0e6516b633b86f28b5314740af4589889e03922c0c51b012a039439b87390e9a1ee46e5816a8a9b017489e454b8bce1bda21bc09502bd10ae019821f03490bae21584370a110ba6175834305d111ce2d685fa888f010c8ed443580723c7220cc05521b10fae26f84dd09a62f0a1f1c5af10b10ede2b9917c8367160c35a85a6823301447c640f9800e0fa2065c1d105a902ee80781ae81531b242d3408b885e17a2002c08b000a0464065802501760014045811918ba3184628863501f2310c06b80cb004a055c0d9824b189a08d48f5876508761e0405481f704ed06ce01a80ca823300140458025019600d408c40f9800a022c065802501f2001c08c8005011603e402f8c5900b6311c02e8c4d0b2213f428184c1007a314462e83f112aa236c3ea8c690f6a1ecc638916f0fbe164c7fc87d305b231548ab8c6d0fda318207cc005011603e4065408b876e00940d9808b011906ce037802506c213f41ac850307c60234048805900ae014c02a825309820fac20c8d671abe34140d98b4c88330f8c046809106b2015c1b0805304a60fac02c84fd0a060154260802502a644fc0d98f131a0208d465841b38e5a0ff40d943eb80b213f42818055098223fc268890687c710e401243db8b2618421dbc0070052023211fc0510b1106ce0d98d62847b177c051420380ba44c20dfc0ff01fa22ea07cc153226102ee2068438800b00140128035011710ec8994067800e4242002c08d012200f4002806700ba016c04583b7017603e46438d471a02007c2c283db00d903e6046806700ba022c00283b70176016c07c801f004232246498c7f037e328c63c880b027615ac6479191194d03e6046805b007a024403687210c1a476c07c823721d503e6046805b152102ee046803d0122359c64d8d4f1b6e007c83c408b800a0edc03380bb004a16bc046805b00ba001401e80910116080c6498d471a1a007c03687210c1a476c8ba822f01f23682101c091011a00f4002806700ba016c01285af0176022c5198153003e01b4390860d22120f8c680877d23b5022e6c88c9b1a9e345400f85910faa01b46de8721011603e205dc0250b5e0234033805b00ba001401e80910c2618e4101823d01760fe40488947000a01a4206423d811a019c02e801300d200942b2857703b9080e01286390c26164c1018d911926351c6868d8d1b42007c20085c722e9080e0df801f04060fe46a78d150faa36f2101c3fb00da1c848b491090fbe15141018d011a2243a469042038afe1f1a0dfcc9b18fe321c65583fb0fa902ee6c88c931a8e34346c6801f080201b439091690c1a1f7c8ba85451b421b143278d9c80cf0014046803d012200940df80671b22357c6608c9300ee0fac322872122d218348f187df23d6351c10180bb045e08e46cc85970c1218e411e42039982357c649802507d61914390860d23d6351c8b487df011a00f411f85af0b2e080c11ecd5f1b1a18d411e43eb88020fac6c6423f992633040128d99132636341f58fdb047e33621f5c3ef042908fe30f864522d21f7c11ec545038e1b546bd4067800a023401e8007012208f41fd858500ce018411f801f00da4454390910907d61f1c65843eb811a01840128443088e0f8c6888d1d0b5e165c10143e38b0a1f1a11fc58507f631d463f823f07b71c8488487c6847f31fc11f813b191d019e2c283fb011a00f4012836106b2094c033801f191231d464387e90b1216ac3b48ca3192e1ecc2d7863907ba03e42548caa80cf01a404680670b0a0fec01e809102a601b4390860d22120f7425383db07c632da1edc3fb0b0a023401e809100da1c8488483dd094e18341ac836104a601a4033815307b635041f1d10b1ff10f6e2c283fb222a110c01291eb19b2352c31c80c8847b023401e80911ace326c663801f07f201b4390860d047a34540308d4f0b221f9a11ec0251ace331c64d808d07f21e5c6db85af01220014034810d00ce165c11e827b845e184211ec02507f21e5c6db85970b5e00f400f806d0e42478c03b80bb08863694101c639036e182a0dfc005011a00f4048836106b21d6c1db806d0e46431410181bf036e094a101cd911abe450c3e88d2e837f023403481dd037e024401e875b000a0edc03687212212080c2c2911507b609ec124823d1b92187c65143db80d200942d7860b0c2618e41248cf707b5080e046806903ba06fc0308091007a1d6c0128005076e01b439091090026359c69b8c9b198e34541018797095e15c46db8dbd0f9636ea1dbc3f90806364213dccb5213e34f211ec9f71abe32ec6b38d6f0b02111c88a4005811a01a4032800503b9061e2028cea800b0094002817f880a0852002c069011a01940f0835900be0d841298063012208f400284031a2a33bc09a8cf0800b017c0318065007a001464d8d15198e353c89f8186800b001c01e806500c6017c002815302fe217c46788ff12060f8c483827b022a32c213dc23f088a1c8445b8d56800b33146888c971a9608fc00f8077046a00120bfc013004a16bc2bb85950aca017c0318065007a18d40bf8cb7196231d42c3801f00da1c848b4860d0fbe45d42d28cd30ad6193c668417f8c6a00f4003823f0e4a) (ReplayFast.packedGroup 6 0x32e06582d69b430db4104441d83060cd420e4bfd8d9e3b2a336c0070209107620e839b0cda0e1c84c4bd5890a3afc5ea8bfd17d1303e1cd90989777303c5dd84d9179536668ae91048cdb19b46cc841d050a43da6cec3e1081936663368283083919b66cc8907067219b26ccc3350cd9365612a825703de41826bbc06104ad357e0c6818b04a9080e12c820304a9354e02991308bd715dc2f54b9d8372095a336cb9d0305070614d867b0cda070267bc6e9234d0936126914a99eb02c4230871f0d95048e091811f00352e7620e837f216d1b2e1ca8a908d731ae476986cb1dcd1ae635c86b51d951fae1c3871884871fac1218b9c973f14948694907920e30ca577ccf519ee033406a8ebe95bb03f473f4ad38126451220ed1f108391dd6246850884831d343ba8165048204340d3830686170e841854445888a39b2550c2d10af60b5252ac65d0dc127de1d08308920f241c5cf49d583ce35aa2e1c45713ed10fe3ec85a2883b27946a9841d087e0e1c2e187c90de61bd42dd852913aa2a9a20ecd5314aa2a845778093087e0e1c2e187c90de61bd457285bb0a521914569874708d61eec20e4aa1887e0e1c2e187c90de6324c2dd8aa11abe27561bc809304c6079c4ea8aa598fe0822550c5c3087e0e1c37a850b0de616ec64987c91aa62954569809313aa1d1c3dd8a0515b910fe21f89e493c70c6c1d4443f887e060a4cac05b025110fe57a837f0b86354c6bb8aa1087e0a6c16982d5032203d46ca8aa513c60de44ca4d9595420df483487470ee22a9c04981e7040d10fe57a8d7706fe170c6af8c3303ce024c1bc8d531542053437188ff0e821d1c3b882070fe606445b482d3072610fa4cac1e7132a05626b1c53902ed329e1ce8d628cef329c5cf45c38306170c3408677186213646084d8d88de03a22e1c9e51866170c6bb8d5f0126079c6a98aa111fe1d1c3b88d838fe630b26bbc28f1aed35ee29c812702ed35de0be839d215935ce2cc86a68b8705f41ce837f0cba354c6b185c29adf0e4c5b64d6b8bee1dea6b3c45720b1358e14783b493ab0de432289d49abf354c5534af38b361a9a550c26b04c62a824cacc7f040d170e579899514aa2bbc2e1851d06fa16fc680c74b1a01278e552809313c5329e6538c309aaf115c05980e49aa734f40c14d4f83d209f41124d4b929e03a26a0c5171a81351e28b836f1a8303f40ae4d3d870a34e614483351a2334441da4d379b9a0ed2697c39b04fe0ed2690c5dd0c85160623585809a3b02540ad4d1986fa10da68ac37d20d134461ce817c853f122c34b866d053d31460588c509a1b0cd41da4d0588d6107a680c8010ddd08f611e822299ef37cc73580db1e5133d66f98ddf01a238f2678c73d0b5133be1ae822282930df40a4906899d71e343a04ce18b2a131266cc055025d334e1f785a699a3078c0ed805722790c3e0f181db00ae0c3a665c1bd0611331e1d1906a834717640d1430b8d3e049c1854cc582260b9a607c4df09ae303a615c45b01cd28ce05885330c011fae5198c2a8ccf1fac333429d853a0b4a660c387192532ee3a18158996f164c3574cb588c232d25fec45717f932d654880b10e3d32c610485bb0b821bdc5f54caba35210da653c709185930be04a8a8a985730bc3848c2a993f121c8ac4c9788c20392649c5db0ded31d61b784368b1302b42c44c4d87222a425ccc35505a11e9e37481ed06cd0b7e0a7874d0eea0b7c3ca47738f4e039a38fd0770ea517e638f87728b87295447f89948a9f31d4534443f85261e5214cc39702d50a5e05f8c4c84872e6437d8b9a80f302cc1c981e704c60dec371814d0a3a024c82c88ff0e821d1c3ba87950e761dc41208243052e0a640708209040e162c0d485f9087e170c01180790a9d264e05783971325322604988ff190f415463fc7710e8d31d647f89ac98db265421b8ad298d314cc87f4a238a3217145114c658b5e089262ec35d069e0d8461e4c5188c2039a626c0bd00350a7e14f865a98970e14835907f053e15923bdcfc7072e1dea16fc24105be0592623c007005e0fb420647a78e3e1e9a61fc1ef04b930f683f8f8706cd2f6e0cd81dc93ab275421b8bda9787417c1d44b7b806a0f425a6c015025d2a46058853302d528ce37f87031851288e04b8a0588ae3f6246dc5c511b527de04b80e4932714c40b5493f815e24f6089816492431e7c1d449078dfe30c2481c11d0a6205a247fc51d21ad07062b288ed03820c22476c6990d3a159246dc0970411233e227806901d122fe14286488f3b1e743b948b78efa216a449c19b03c5068e1c282810346217e0f4822490b70a14321477d8c0618142b243f38a521df208cc3f30231073606b81cc909b161c625481f86f24582304c2810c1106ce2b581b284d3099c134481d88a6444a40dc53122d520661ba8dce809f013c46d480b80b6477a001c04300051fa601a918a82a301248cf407982a201e23f1c3790ec916b61c385ac8b530df42d4420d80a208323e9c37b1fc512be02784ae8f971afc81a442b8aee10aa21ac57908691eb61c1904080cb0194877479780763f9a3bec6e5085e109488f87c48ecb146c8b1475b8a361d0c8b14733a19210e411141bb8376014c0ee472b8a2a03f41be815c8e4b06d48a547238d321a742e647178a4211fc2a146ab86da09b41d446458a2e)) (q (ReplayFast.packedGroup 6 0x2ef286fc263159142ee71c81431eb9247e18f891e969b003c5a647798b8a0dec3bc4db38cd636ca578c52715e1262e04c85c1131503be0a980ef02ed42de29390f90de942b63318b6a85db0d9c1768252998b0e5466250998af61a1279ac6d30d9e3cd284ac32f066a0a9283cc57703493c9e2558f2681df03bc1b342fd85ee0cf2077c2fd01dd41de6f281431d0941b63128eca8f470e343d14ae580122b92835c009000e030a060c015002203022c0c397015e1602834c5e30ce61bca833c6cf1fa103be07790618cae0a92810c6250dda408282fc5730d152cde2d78b368fe7044c3f9505580c242aa828c0af0c01410629c917aa06b1a7c095503387062a8e1cc8aa2a01f0a545b54ff3870617227f8c36b056d2c968d5864f16491fee3fd8f8c9fcf1cb40ee4fdf8d2e3f7a7f1c697091612fa7efc69b0b9908c611882e49fbb16648864fdb805a44127c7c46501d133163a8879119892db61ca8b6c86e7079c1b98712998b0a5418b8cc49f1b0ddc3774f878ab646122fcc5f904113d5e18b82b69e3b1a7c36d4f13838e088a04fc19d013d32ae6558a909a570e246954ee787120d9a769c19f044d1e8e18a87a296d70dd45b58dbc9d53020c20a40c5802a004406242e7862e0b9a6f9d095103126961ba80fb134a206204fc09f044537261ba8dbd212a372232cc659091a0a926dbc2a10611360e13e81b5073e42326bdc48f0cb535be36f8ff30dc1359e37382a306cd32c600a800b0145322e00a80a2986306740ee4c2d870231b203cc07902f9152e1c4854a80f301e40c14c298312062c0ed4bff8d3e1b7a551c3310769172629385c880f32a8c03c89e48ecb103c22b844a80f31d941ba807917fe2fac21b851b18230254606c40f08ae2fa63a38bd58f76106a03cc0790702152a5b5c1011b6d2cde0ce809f044d126e24d81068ecb10743b28b3c954f0a24467c38115e91d964f2807905120e0457a839d076a0cec18980fb06ea30cc6f9909520d11d262ed86f080f301e455345e187062bd2275c74d119d0d1e00b800d01410aa629485e083f3076c3a481e080f3060c4f28079055210743b28347167a0e0c435831301260de46e687450f1631b40fc8c3101f60d0c1bc82b70cba198c37a8527182107e61bc80930706324c6e687450f161d1c3dd886b062607e427584e717d603ec59b842083f30a1c1c18af506f2024c6498dcd0e8a1e2c3a387bb0e8221ac18980fb01260de40a68b3716d60a540fc4b6b96a62d5c5b4c51b14092cde2dd81ff0de6197415c434780f20e0c3b28c93014e0aa420e8b3d07060a1c0498379083a37341a3834518590d1e1c1886b06260a1c0498379083a1d143c58b37068e03ec15b8e7f0cba041c29386f4966f1d1c3b8874119160de40a68b6b040e1e523b2c37905520e6c03c8383083a32c45ea825f04e22bd41da8b3717d22da463683130eca0a54614874501f61e2c15b865d0cc61bd42938c0c97ab01e41548cb1014e024c1418bd499630e6c1c1809306f2107429486f50cba2cf41418af5076a2db4189829501f636dc0ac4ca7870631b61cd8283165b0cec1da4b2187061bd22f0c5e10ce61bc2154c2a902f92bd61cc832f07692bc633a86f095cb001c06242a98552060a569c0ad156b0e846bd4a558166359a4c5cff118fe1d92154caa713ca01e41c182a91926029c20e837913160c4c52a8ad3156a31b419d832f0e8a03ec5788abf0f160a5415b865d0cc61bd42938ae495a70de45698383083a098c0f38b6b194e2c8407e8765165a2bd43a34ca7883a0e0c569826303ce30b607d8b6b86f2056473f8747020e2bd63b8852720a2082252ac3b3131701e41c18ca70553279403c8af5012610741318b3d0706079c1bc8c2d01f605643a387711961081e1548206919f1e7c35547f3872a1e343a682e502ca069c05682528a9f02c440d407982fa01e40c1430f871a1aaa03cc079186507e615a81f90f2901e603c898b061e153c4f24749805a096a187c39d061d153e553898b0a9e0a3c1bd809311fe1d1c39d877115ea098c0f38207119e08222a7caa711fe1d1c3b8809315ea098c0f38d82861f0a0c1da834d069e1c940b685c680f32a9c52a841d00f229544c5874906f62afc4d6854f04c6079c04987470ee21fcc104820716d216ec0c8828f061e190a3a4c29514aa2bd46b781e713ca0dec371814d0e9223fa52acaa714aa2a8e20e8b3c94ab279452a831716d9233e2dd81910c92233c0f14a559546262c52a434983f20d2252ac28311fe1d143c587470ee2024c20e80fb14aa1ef45b5837b217634025b5c34706f61bb41054a5591fe1d143c5837b01f6295415b4aa3883a2cf47548317064a2daa4c5c31306760cbc754841d131629a452f8aa306ea371407d82950cc236da754c41d167a27941bd88ff0e8a1e2c6f9cb6d18620a5433080fb056d373e1ea8de2829303ec0a44dcd81f60562120c39704811ef675d8f571eb91e8e3d187bc9b9304048194dc58a3a20623d1c7a30751370633c86e09b7b0dd428b810102b92cee015810292070e544814b258aa21a124d2c7450f160ad2436c011020521ae14390b680f32cec435886d134a2c0455a8a5f00f22c926ddc2950a3a03ec40c8db7a12a0ada3ffc7ff20b620626d9c6790ac9340628e837d1a0216a26d4c4090981369600b800d0145) (ReplayFast.packedGroup 6 0x354432a8d930fee07240e981d50fae106c32a8d931b7e1d8c3e1886d8b261cfa3e1cd510b2201440d787690f66449c1b1835b04aa36e411f8cc9018e05b42558d168eff2f1412947639b7e07246a886e9045e08dc1ed8db88e7f1ba437381890afa159232ac1c903aa074c6a88d810dd20d8c28286e706ca13ec1ad84f306be06242be84071fba15946df83090b2a0b7412a8db9046e2aea20dc02d0dd21414373836509f613cc0c4841b0afa3f742b2857f0b2a19548f686d50a8a43c431a8dc3030e36b220dc41b0dd21b9c0c4857d0aca15fc2c9873f1a8a356c8f686c11aaa151439686351a991cfe32a91ed0daa151431a873f0fee365c3968d8e8e7f00043968db08cab362c3bf86bf0ad2151431a86548837106c6be8d9b0daa43c220dc5850836361c8f68dc30e5a36b431a922c88371614878861f0b4a15a420d89550daa19566c2872d1afd106e36a8d448327442430691eb1ab2427c6a440f7822211ec17f40bb890211fc31e8639014e03dc05d8de71a663b5c20d8e730caa029c7718ec11d5e07fc2b781931d960e9c01783cd079615e428f8ee50de21bb41578a75221a298a0c9c02f0326073c75b41939d8216440a88763218a064c88382a7004e3a1c43691dc8cab11fc24090c8883702ec23f80a7090203dc8b38de6817703dc23f80a70c72120430987c3083602ec32a8dd71e921cfa32acde90ad2195439fc3f71bc519568588ddd046a1b3c8d140bb81ee11fc0538639083637a42b487c30902184c05d8de31e9242c46eb88e91bb902ee07b847f014e18e420d8de90ad21f0c30985850176375c474804b1bba195436785a10fae44241ee87c70b1a129c6ed8deb060a04b232ac41b01ee195205dc0f708fe029c31c841b1bd215a4309894501763774128873e8177014405d494581ee106c117873f8caa031a20dc48122ce106a31dc1ff220d106e39f84811a6611fc05380f70f8618e4309841b0c7600bc1e68579128a159c7748ed91d721b142c2917323d525162b48d3307ee3ad42c391eb0c1a1f5c36785a28c770fdc737441b88fe029c240844f0c2625142b6863b0b0e23a42d28e750fb207fc862841a8c7715b475c8eb503fe161431d841a928b11fc240894521923ac24a2c6130ad2251475a8e6f11d3012447449458ad212043098585128a399c01685a50fae442488287c71cc925162c285690902184c02588e91d4a00b48c991050f8e3a42474c23501751cfe24088e8883729e44c28a7b0326441c207851b06ea009c39f841a8f8718e431e84810c26377c76185690f863acc474c05723b91f0e3e18d331d7a161c47486cf0b421f5c88487c71d26441400589c891d3015474986cf23061f1a3e1cd3307ee3af207bc48108fe03dc31e8069234109262bc916c81ef11fc05386390c7a12048588a5101ee3af476c86cf080609240a38ec684931f0c0698e6f08ee0ccc0e3824914fd1f0e47481c703fe3aaa07bc48108fe18f431c80a70c2629442c283fb01ee3b0c2b485a50fae44243e18757094e01142c687c702863b147498e7f05ea018486c47c3828e3aea07bc48108fe18f431c80a70c26294422780f714da034c1fd87c31cea11dc367832f066629fc1368b7e8f87034c1fd8585008a17d42b485a50fae44248fd87570f86071c12447c38a5e29e44c2840f0a361d943e187b90835092613681ff04c6399c23b8251065e2b1207bc3fb0c260924474893914da071c75880f70b8a00844a28e7d0a463fb43784a6d80d243240f14a51a1623b8c76b83f914a2071c0a38eca94a33b0403481e31d5e07fc47480d31ce611dc128832f14a2099c536465588fe029c31c863d090214dc6f485410ca9468e2c385a30fae18340a8820d1bae3d246f146559bce19548d0d0c903b919563678c4102a642c42cb8de30b0a0fdc8c487d722121f1c6ed816d1bae012c1ee858d094e37ac89d83050c061abc5a684150ca9467e19b886aa33b46744b885c5129946762e085bf12a1466e2cb81dc8177161c05d49d5816a275238cc3870a461c628cac5410a1112de25b8e16a31b1a7c094518b803e47e2893c591224d2f7654b85c517b9460629a8eeaa21b0dfc88683b48cdb00443364d37870234da8bfc357076945f61c186f2a2db147c831516b8aea17a437491f4a2cb34548d481688bf720648d485faa2c7176c578514f8706324a70ec0b51c3935ae05a8d6a9a430a346904d1d8a3634720e6c04b039941a61c490689af70dd48a742a3854635ea1a8c361000a16ec1a88228939301444e44eef8a463bba08dc05b02351d6e1bc875a9acf05546b34ac3871e0e34561516185a63fb4168515786f2057a8a4c38b06cd45162bc83d0a2870e442fd513f80c2452214cc0af053144ce5598d191321448657780d3019e035c6f2511f81be03746eb511d801e001c050511b8b3a159288ac4db1501444e01a83cc96f710ec5bd510d86aa0d2c16940a5802a002c05240ed81da0412885c189221541662889058a2170634112510393722e1c04a8936a20313544ee50f987320e6c71448118aaa204287bc5d50bb60f42877c1890316077a4bdce292329214e04a897a901f214c4098261101d214e136826710a514f62a8853c8a1f143c288850d139543ae2ba85f0a1d315d41e44b7b8aea2dea4c0c09701262602341c5790d052ef626e84d509b6))) (q (q (ReplayFast.packedGroup 6 0xd7c0c48137189e316c7ee830918e61b0416e84fb0afa062427986e90a0a0d947ee86df16ed04de0a3811b8082012c1ad835f0312315c6a280430e7e046c6be81370b2a0c240f08d811b0e054439f85951b0e36042bf80430276360420187ce8237046c6c041938f663fd208dc73f0afe012c62b8d45008601041fd81e10326046c6bf87cf0fae1f7c306910922d206bc895822f197e016c8da8c91003e036c036411b87f61ba4372811b109a361410b863f0bd5046e1fd80430fae183488481af07ba08bc253849d1b0e08fc08d8cbe8327184c0c986251b09054630986150326361209dc7d70c1a06bc001822f083104de37485050dce0d9427d84f31e2e12f42cc8fdd07de1abc352856705b21ac40d88d808083012c09b81510082163426481510082163409d83a7095e064c36085830b1a46cc30687d707b61872257c6c10b06163430984af0a8a168c20083fb0a9215a42d382dd23661d9c3cc86928b4f35346a4817f1aa912be3eb860d23660e9a09dc04102a216341d385a7095e010c84584010276347c31e8d128b4f12bc0c985a70ad2187609d8d1a8b4f1b042c185a30fae18342d391b30dba35622d3c3a700862022257c6c10b06184c0c986551aaa340c6ac85690dba169c3eb9109095e187236ec3fb0c3b18746a446558c26064c3608583008644b430687d70276347c68d918907f6187468741938dd21b940c9461d8dd221622c6c04b18c6313c624873f0b1a1334635859518b60fdc3ea458da2ea18343eb87670f320b7436085870b4615247a844cd8dd21b94309861518ce064e10b85ea8083012c02081930f8631ca0c9c73f0b32064a264c13b1a2d010639f804b0082313c1d3c13b1a05010602580410b2631cc0c9c13b1a450106025804106be0d6c183859f03260b6c0a38c48832713ec28084c103260e9a1edc5690c2a168a1d3c04b1a1e04ec62d41938d521ac42bf920b0c1a1f5c02583db074e184c0c9813b08370fdc6314193809615140c943db8d62312468b8d1f07f643b21d3c3a7027631aa1d3cb730c36064e09d8c6282a3012c0f0413798ae04f4685404b8392074c0ea804b07de05440c98137176e0d7c1ad830707de00b41b186e709f6140426086af0afa0f342c98255074e0fdc6b08d491a1e366c16d861f046e0ff45608abd1b1e11fc2668abe874f0fdc6be427b8d623c8209bc19302a2012c0ea81c904f613ec28084c906be0d6c18383ef07ee04446be8d491a1e368c1d382db095a04dc5b28ced09461b721d3c6bf0daa362a0a8c04b02a2074c6b481d51b020e9c0e48d5103aa360468b82db06b60d8c0e9802d00960fbc1af83072232094c6b48cc9046a0d4c1da8ab884f7012c02c83ef128506a637488e88327012c0a8c3ef1fb5012e025815104f6364a0a8c04b0c3a18340ea8d81039235440e98d690326345c88480510b2208347fc91271fd6054411782d90352129c8c38db884f7012c30e860d03aa36040e48d5103a635a40c98d170dce09ec6648235009205440d5912d0afe0b642c68dbe84f707240e981d5009635a430e860d1b0235440c98d17204623ea0c9c6e9009a3d5416d8feb0afe06ac13d8db88097187430681d503a60724374835b06be195402583070326161c8f583db0dce13ec2808d0b1966014c20d8d230f86343c26080510d5e3fac2c98d1e883713ec280868f05ba1fdc26181ad1a1e08dc3138d1e87b701347aa9175035e3fac6c38d8b045e0f6a0c9c04b0392340c0ea813f1a89012e025857f0e7d012e0e481d303aa187432a860d0dce012c0c991eb035e482c11782d90352106c2cc858d897a1aba20dd1090c1a3fac90582d9035e08bc8f585050dce13ec279850108361abc2c98803219d106e25383dd1006330a0d4c2d903aa06a420cc803197d06a630e860d225a200c66a4193809607240e981d50c3a195488481a91a920f74253819308321ba41b1835b0b261dfc308419383262f1465c44198392352430e91090b1a356a0d4c1c903aa3514016835b06be1f0c184873f0352051466f41a980aa10641f08072809706a43e181a90392074c0ea861d0caa1834374804b00a2251420d886d046e0f6c6cd486d835a0b64401441b86c60d6c20d404b839206a40e9836306b6012c20dc86d04a9012e6a4804b218632e20d4c1c903a6075430e86550c1a06a420d89451a92012c65c4945a3d60144661441b86be0d6c20d41a9835223ee1af835b0392075420dc3090fe906a647d81c903a6075430e865508361f6c3c0860d005a0d8c1ad8253035225148f58cd505ba32fa4a2cd45197225146a684092209251631a80d7063609e20d4c1a912a923ee1af835b0392075418481d30c3a195430686e906c6251412988fb12aa47ac11b88e9199d25563748cb9047223a46ac48fb835a2aec65c84091a9a035c47d494586be0d6c0e481d50612074c1b1880322a20952474c5950c211956306835b06be350c6ae8655061235e416e8ff91ac2101c5a846558c1a442432a8d610f87166439f46559aba1284683820d1ff2449c11782d9094e461c6b8823f178a32f230ec1d503a607240c487d70caa35a46a18d5d0f8635e42c38bb51aea1ba436a8545231245e46b685930e5a35c430e8d648f87161c3608545231235b439f872d1aca1fdc3b1c61d1ac216546b846558fae07540e4841b1b02) (ReplayFast.packedGroup 6 0x2a63738d72811706b47fc822f046e316c0d48c6a8043012c020800300ea0084358808b0d8a31ba045c6e70dca064a036c6e90dca184c31a862918be022c63340218006012c2be804103a2314c03a85870dd21b9401091890a8a319c30986350bd210bc62f40218006012c02081d118a601d42c383ef0042168c2b48c67042a0ff462f40218c6a18a462f821518cd000e03a802107f6000c30687d70082074403680a923ee35d2054c04103a201d4001876922d218343eb802107f601b4021918b02761fb465482170856371a036c6e70dca0b1c84c806d0d623ab2010c0030c1a1f5c03a85870082074437386e501520084163909900da1ac409b40218e7e15f4374850506ca13ec2798189026615ac0108d751b3e100431a8fdd0a8a1afc6ea413788063ab2054c44f0dce1b940548021058e426403686b10c66100c2a240a98b0e1b9c37280a9058e426413d806c8153161c054813702a210146b040a982fe08546cf83ef0151054609b83ef080a04ec6cb41378afa0d8c1a984f30a02044426384a5045206ba099c1330802169431a876282671ba4282836509f613cc6b28d8f1b5e3f742ca8db11b5a1ad430f85a2800701d42018002804315a42b58dc71b5e05fc6cf400380ea01040e886e90a0a1b9c1b284fb09e61b940c4857d0e7e008400181330b2a3f746b88d79036635d416390990d6243b2099c0031ac247dc6ba806d8afa1b9c37282c70d16128c0a18ce280071cfc3eb9109000635c42ca85931ac23fd46bc4003800632f43eb91090afa161c021920b05b2111c11786e90a0a0d9427d84f30312200c6839175022e35e43ab8fdd1ac1008602180750b0e01047f58137026636b431a80df00da0b1c1628dd119f215ac01085a523de141a036c0431fd647ac667857d0b0e482c16c86e90a0a0d9427d84f3031205446e98fdd1b3606ac8c58ca50856370c42687d72212449c08b8d1f00b601b20d5c72122d244243ef91270a8a129c35886a882a3010c7f591eb199e1cfc37386e50d1e45d42cf8d1f00be01b4652918b22d21f7c0d985451ba21ac484c406d808610ac03d8dc321aa213407587df19f245a4010806c826704dc03a91eb0e7e111c11785870086482c02086e70dca164c0a881ab231604cc0d8813b0366085c130842b193208fc65442618dce1b946d58dc7047f18d44b29098842f15f437486e5058e066c6e38ca9087617c20d8c0750082161c021920b23d604dc39f859302a2111c11781ab026645d48c582d90fae442489384a70d2203240d8833903360cd45588261175106c602081d1042e1fe40d88c76842f32040d8c42b0c9104ce021918b05b233546d88cad0c6a037c036802119fa0b142158001109a1f5c8849127094e045c0998d228357161c37386e50e4245a488487df224e032430985450b4a1ac4348856b032637520a8c73f0b2616548f586e70dca330c6d18d8f22ea18d406f8d0f02a245a43ef81b30a8a367c3588193858e42620a8c05b0086462c0368c95004201ec1658cec826f010c7f5807523d61cfc223822f0b0e04dc3eb87df22d2462c0a885950b26064c6618da3192a45d403d8fe51a1d064e39f80750b0e47ac0218feb026e1f5c3ef9169231605442c9910924160b6489384a70b0e1f1c0a18ff51a4633f40998cd482a344242be8ccf194a42cc03d8d9b0e6a1f1c02d8d1e826f010c7f5873f0afa01d402081d100961ba428286e706ca13ec27986e5031204ec09b85931fba370c6cd842f0be21fb45ed8dd10dae426209bc13b00863fac39f857d0dd21b940a88595026e000431c808a82a31cfc2cf817f1b8504ee314884c826f1cfc223822f0b3e032430986bb0a8901d602081d1009635a46318d51027604dc03a873f0afe16542c98d931b7e1f5468b81930ed21f9c664804302a236fc2c7920b05b21fd20a8c6e90dce164c840861105b208bc0d5407580ea04dc020804b18c607446a880431ad236e47f5876922d2462c64e87b30b1615f48598d930f8e054468b4075826e01040258c631aa2010c0e88d691b4e037c03a8db91fd6188c3b483df22d207dc036802119e606be162879680eb01040e88da7026e354437486e7031206bc03a85950aca181c2bb864880eb1cfc6c9859103a235a40258c631b4e037c02181890b2636fc3ea8d17007606c428380750e4106c602d801f004232743568cf2835f35446b486e906c60d6c1298cc90c2216ac2ca8d92826f0fbc0258c63036204440208d510096318c0e884f30a0204dc3cb82c7058a129209dc13b035e345a0d8c3f91b2506be025813d18c504ee02083330672012c63181d1027505466a880431ad20d8c1ad82551b723fac11f8769199245a402d918b236a327209dcd5106c60d6c39f8797026e364c09d859304aa36e41fc823f1006332209dcd511b7e04dc6c9873f0afe010c6b48ff50f6a45bc3f381af199208bc401413783ee1cfc2be80431ad216546dc8137193a087c8598db51b4e186406f83de826f1cfc2ca8db903ee010c6b4836306a6022406c822907be05fc3118da68267016c07581328237439c4054041826e01040258c628083046c0a3813b0096078408d8041189e0144025873f0afe0fdc36a87f718e6164c63584cd047e151462287d700eb18348848ff9035e01d41ee413b8afa012c08d86e90a0a0d9427d835b09e6)) (q (ReplayFast.packedGroup 6 0x1f9c29a85430716058c009801701860b0c446438b82f615842ab818d031211ec24085ed04460e2c1d682d320fd0b0e2998fc721fe1f54409881506620b0a3eac18d031e1f523f3c163031a004c0c780171046030c44d87d581622a4465791488f9f1f3c40642db8a4619d425282db24451f3e15681630032003408188730a461b942b08557031a004c0c78189002e1fdc3e7883b01fe135c2658837107a14d406187d50a8605ec657847b09020e0c3d685ed06ce0eb411147cf9fe605ea156c843055a20aa16dc8030fcd0ab600c800d020621cc3e782ad05b61fdc0c6818902f620241c1828904450b6e439831305b605e41ac8313031e0c8443a88810616132c4414809862615842ab818b02f61eb402585ed051e07e2156c7cf03121fdc2a58809055a148c372818d031e20b40bd831707063ffc424482d801a004c29b81790a8611ec039832101f621fc0358dd89013024c190884502f221523e7c7f70a461f3c16d80fb1d02024c04a88990a96211440485370ff311ec2a147cf8f9e1fe43f3c5230aae003433a84a50fce13dc1e6880b8902150a3fcc557001a0f443e7c7f70a46155c006854b0f9e1fe429b854308f6200c1e748098126215c26b885c900710bc57847f9908a213c07d809304e245c473f47f7801a005c050854b1b4913ae2758a908fcf15842ab85c915e20e242f647cf8a461c5c23f85db1f790ab663c82ad19050e2e006818d0312005c0bd80a30766088a16dc6750dc108ee168887310860634169818f00320034168810305b603ec674836706ea053414a80130fce1f3c1c5818b1eb6339c1d1817310ca3bcc11d82350e2623d23f3c7e7073a222a3f3c01300321f3e0948f4d022621421acc317063621a216dc31705a221ca169c00d002600640a982d102060b4c094835905b6211c0898d09028a335a16dc0190026054c169812905b6342409c8ce485b7062c0c487cf055a33fc16d8d248f9f337416d8cd686b30064009815305a604a400682d1020620cc43380fb19ca04fc66b42d386b2054c0c580130032063c3e742d1801a00640c7818905a60b4433e81048587062c0098019031e0e7c8a5830920fe1a7c16142c585020b123eac839016220b23e7c307206a0c223e3c87106422222173c29505cd1f0e18a900e8f83115473047b595de448488f8df901b239c23bfc097012a26423bdd19d11d623cc2de88f68e53096439482528ed310744a0476384b2357c14b452f801e001c051411d823a0c64348839520c9085e10b8436889b14bc22d83d508991d5e7a584ab1ebd1cfe207845717a91cd6246812109851c8666c800b22091c7e0498aa521b51bce42584a48dbb148c29a854315e219d48b68eeb0072061a360c3870de91ab670e8fc68423084410e83668d270e2469590690f8a17442b2465580be0f9a328c5af0b2a159231dc651092e1a2a070c0e1129e057a30ec5351f9d0d961bf83648c2b0fa42ac841489f700bc1e5404189f61404054804085631b9c37285790d090abe00182af1a5a34fc1588cda855f362415782b319d1080600182011a5232341028d6c804300846d38c6307ea364a2f5c2b318f9080600185eb040234ea2f5c1ff03fa328221cc00306c60d4c1118439093908061008c848b572fec57685f71845169e2a886a48b4b03f40ad416186fa02640b045a386ba0d3c16845918016456a2c6c4d51539106e34f841a8a0f0e64283457f8652438a2bec39b04fe42322b4c28f15e9159e1c184c68a930de46a0450786523fa2282c38316591336147864689930a3c321449d86c61272263c28f06763442257cbc3228509ee1bf827a89470a24449449d80060892248c379131511ce001836306a609fc112442b87060ed20b5c71f02d506ae13f81aa88370ccc82543df86fe0f7a20cc3890f8910061d28fc287f70e5c2fd43df866e0ed21edc39720a10e9e3a6829886cb2e641da42ef8712177437942dd83ce02d43bd42d588aa3f62165c527058f177481242c58bba217a13dc329092108fe1bf823e84c314a43f5423f85360ca416a42178eca1f043a0420d8162038a0dec5c5103d06ce13f9096836314d425f41af8d161b820d6c535098106ae1cd910e8353148c0c9c5350a8505fe1478b2c82a30dfc8cf413b85de46da09bc5af0b660962099c5510ab217b2045c02f0c1d01d67ac84a480db15bc31d404b8a462c82023c69b097d010626086a880771b9c2cd82f50d4d00868888c5f07f6363a001c03b0042000c0e381890afa01040a38d7c80831ba4373911a80770084001804b18b6167439f40218006071c0e2804b0dd21b9c27d850107a600846318c5718a6161401d86d5008e1f5c88487c7189215f439f9123037206f42cd8c6b097e0102023d1550a8a159c0364041a13e1fe4622403b8096106c010c0210006071c0a38d808043051c001873f0b361ba4373857d22460fec0e381c51aba361c6c5861f0041000e0258003189e010401d813d0286340c8508cde80431afc9138ff4800701d402580030266316c1fb8003009601d401087d70c1a01040e88c530266316c0288feb18d6083411781370b2631cc8ba8c490b0e47ac622808b05b244240239126826f1ba430841338266165439f41338006012c635804103a2314c01087d7046e01d430f836306b609543f2858708e62bdc633817f0c8d) (q (ReplayFast.packedGroup 6 0x1348d2401986021bd200bc139028a3e5a009c13902863862006c83d05a200340098359068d004e009800d85a220340c68189001a0e243fb8222801b0b44406800d047a20fa006c2d1011a203400680170146006418683810876442a046c2d1101a063404690730185004e168880d00260c44459401385a2004c162882505b6209a186c81700260c32061c0c307610236168818d03121cc40464841870e1a22415c099190e1f8a411c5350e2d0ec6411888511121bec4434347868e229a168c83d11660ec441582d100f21c0445643b1851e2102168c84107660ec416888b10df60a3c4564841907a0d1c453883f8032222a405c51f10150b4616880c2907b004c415483b87460c3a1a3c3471115067e0cf8d4e9073191c2d78648906f0a140f0c1e1005a076a41ac6750db120ce03f842921e520c629b817a905b121c8af4829850241f2410c00b000e04ba0e0c32d03810c2622f83088423000c10845a58a2e16920b0c51b02c120560a98cc6901309944ea41938a3e064a39ac5390e691f9e1c08d2e8aff0e642bf431d86ae0c7224ec35309391e8e2048d328c17000c69442df87260b7a2f5c1a30c150bb61cf82ec8ac70e0c77741c1873e07022aec62d2041155e1b587a2887b0dec46d431d86c63172162c38905890c3e3728ee6861b10f444542c58bba442a156c3890589004e00982ac8613098c05990588027004c186817c85b71c1c45642ad8026060a0c7c28f0305062e1ba84368027062c44582db0fee0c74156818f001a004c2ab847b00e643ba0c7c18d0dca0e0c0c787f7063a0eb41b384fd060f148c2a142db8fee0b6c147831c85b7062c44542ad87660c720c5c3a50fce20241c382ad06260b6c0c5817a85b70b6c43c831510dd0ab61568e330bd620241c38369055a38cc3f3830f050a0c1c1d487a10e7a210c431887301263732183c38f10c9062e1a587e70aba062c2b1818f06120c1c09386a490130ab471987e7061e148c15687c50c7e2ecc8f242ad8fce0ab22b0cc2f18e9155e2b085570f5a0a242f647e78e32030a18ec18d03120e0c111808c861b054c3728808855b22b438488b08033205445980c3061a0b441c28863061a006429a82ad10850c3640a833901850b86803854285b70c8c18e8866845708ac31f822283f718443204019902a030c0fd831305a20e141a588430316004c00c818f1166218c18d887d060e04ac29b82ad85b630a41428865105632242e28717113107ee40a80c3108615740c580130032158c0c781fb0d5e0cb4168834b060e04ac45988a50a6e132c15641fb902a030c19c801900262054061830d025e210c1688385114a0dbc0c58189116621f443186e30a3a0e3408b8fab1f163e4c17081fb0752097c40641fb829a1e7c3d087950e7a07ec8ab430d83160cb43f3830c902b22cc37f88b0901b203441547498a521d22406cc29061e023419c80c303050d1e38288b2861f30a41a38815101a218c43e836d01ea0c4c18787a10e7a210c407c09302b1203640688290dca20841c3907f031e062416b8681102a02340bd83a3101e003400b80a110862284431809315b920a64598c2906260d1c40a882910c221e418787a10e7a23fc41f48298dfe2052411c823115e1c2445548238dfe1c0c4544821868e30a4046833c868f0d1c40ac08d11150d1e614832b0bd6003400c801710c621cc05088430206024c1a345eb84da218a1a3c0fb1cfd023604683ab18510c4645386fd116102364318347011a003400b8311014208042dd8815105621cc0c48843012634042f58c84902b1b9443888291082024c07d8c7c90270d4c1da4347811a0d4c686408d98520634009818f075e0d9c1a3808c901b0034009801701420232404c39d070641fa401c33b0dc108f61c0800d031a062400b828d047a442a3f3c18b002600640c7812b13ee04ba21ec2db11650c46006801902050b4e0588c96855f177c21e423b82c605ea061c0c30aae00340c680190ac6063c11d810306221a2c3f383b307620eb41698367055e21ca3f3c23b06b30cec6144311847600640098179062204ac1ac47d58902191a3e7cf4d0286386a1acc55d0316158c0c7833b212630a41d683070d5d0c4628f85350faa1f3c2a1423b90e60d6411d80c3001a0064445836b064205ec18881031142147c831865d108622cc6dd887c8fab14d400980191dd6463430e47cf8aba004c86547c78cba0ada1acc0c31166210c0bd823b111614dc156c8a10a3e0b6c2a1882b114a15740068013002e1c5c24080a311320fb444f8073112202540358dce8477030c2ab800d0032158c249868b021208ec0bd83590f8e0c443e788730642199415647cf8996228a3e3c0c302f60d643e787c70cca21ca3e3c0c302f60d6429b88710f8e2104414887b06ea145c6a3838d0e8e1cf43dd87a109ae0ea4447825f04e622ac24087170c92227444b85bb012a28123e7c87310fa1f0c421435990d220d444484cb11060c4443a835907170a546e443118316063c1d081270d3e0c4216dc70311590b0e28f8542855b0ccc7b6423b81fa03fc41840c390e6003400c8103055a058c16d87cf018603ec372818d031e1fdc41082c318f205ec1c1836707320eac11d88768587024c04a885d0a962252061c37502021fdc0b185230dca350426b84cb0e821d340bd83830f5a) (ReplayFast.packedGroup 6 0x278428b8a9f0126229c3a3873b17f62cd423081010642211443f887917920ccc23d8f68914f024c322815901f62caa1b9cc2306e62e5c452c70918490dce61181c103062e5c4b38be70e32228c1398373068a0d0c4f08b3518ea03ec19087470e8a1dc43c588a11fe22a7c32e8f9486e709cc4f08373166917261c485c886e7146c42242078ede0dac1c781e7040e0dca451c36f06d6268a450c0970b82082244fc5f722a522762f185d10119226e5cb870d184521ee2fb87c090eb166c35745b990f616e22ebc3010c8516e6529826714dd13ae1ba815e89d314bc898410f90ea043a186c30d012e02544c4430d950e024c4e142df8e0201e216ec285107108360cd83648383309c10683710fee259c16e889d05be1bfc44f84e90bae2a7c5218c2504da2fec44d84eb0e9a2cd43cf83a906260c6c3708b670e2e1b7c0e084f9061a180c0f885b8913f14dc38b84e8913b0b7410687f705be13a423f85df0502192244dca4315222fea43cc38d16cd1ee637390e48baf0e4452142df841a259c5f38bfb13c214646088c7485bb08343fb87b910f2175c576847f12ce099c4468bfb01661bfc5218a9f184a13ac16e81e7166a17d416f8b67065a190418686de90f31ee410687f70bae2bb444685df12ce099c5fd80b314863f1c3a9873b10f22f2414590fa911b14dc38b487980d630aa3dcc20d13c2259c5f38c75012a1d1c39d8aed04ce355c5fd45d7841a13a63818c22848302543dc420d8fee259c5cb89e106fa13a443c817908fe0904143820d107a175c5218a9f11fe1d043a2874d0f163094446827b17f62cd444d8a9101f60c947f045d7850e43ec3ea85d705b60cec8e5420d90f21fdc12084e908fe05e44b389e1107a290c54f88ff01261d1c39d8bc917f601ac22d820c9137198459a48979a6a04aa41ec287112d090627487f710f205e44b389e106fa0534371889b14862a7c57688ff072e02bc0f382630e821e543a68293107a0e641978240913711fc14688978bbe1922449c28d0e2521e63fb89e11126225c43c4899821a1c96141832f15ea0d34392489792ce05e45218c2317f602c42308c2d0a3a179c54f489393c21fdc43c896702f2031c06485ab148621d444983311e6e225c3a7873d028a345244bcaed1f8e2fea449c12d1e1621ce0898b6689d32f9c27487f713c221cc14389671a321d043a387bb02f2290c449874d119e2232439cbe712ce34643a0874d02f221cc5218897153d21ce68c87470ee221ca44bc83d112b0e041468af491272fec5118a9e911b2d9c3658bfa90e7221c5764869870221a241ecb6715da0e5449f44e990f221cc4f0888d17ce308c4b38d190e8e1eec3a0874d012a14742358893148613a487f8b6706621f9c2f780a7107a2a7a439c96713c222345f3809510e6290a449c5bd1a09085e29980b1042d224628a86651f19223e0f38263041122360bc87f691170e8c0bb488989021922443c26303ce10f2442c06b1f1d220e1ca811301fa459243fc06b1b1921e661186fb184921d605780b115b521ce6118be708d6308c5768be704d614642de87b9815e039439b87390e9a1ee46e582988fef308461388791842309c43a887f184e05f4439839d13c2054459a8d7b0e8e1eec4b38bfb09aa136c6058bc907722f9c51187f7153d128e19a84a290ff309c0be887f10e6309a43fc87510fe22061ce87f690ff259c57689e1153e0c245fd487d851234da43dc26d21bd21e63828b9690ef309c43ac701184521ce37e8c248e27177c87d45078a0e44fc2bf42318e9e1d443898791046121c62998870901b203436f482b8b8a20aa41bc719036a0ccc0ed81f9106e1ebc2ea81a490e317dc05a8fc7216a1f02437ccc521fd21b61a28c7f1b4121a61468aa290cf15e41e443b187060ec2432c5d522f908fe33e823e90c70a8485e442188421d1a430c69b0d2e023242fc295063242b2275c321072213aa42ec539047a05da42cc1ed03d61ff242bc6df068e43ea42ac27f04f5058632f816090a3077c1d981dc887f189421f484f8a6a45ea36ec51f090e1c6436e86750de50f9e1f283e70aa2001c1e6484d80c60fa227bc51f0a8613dc33a875915e104c62cc813090970f2c1e480071df521261e490e90af21bc2423c61500120f32422c36f06421d0c40c45578d1e045c2ab48319062150a421c29b061510863dd84208ff314843fc483f8a723baa41ec271012617043f18ec30e8e0ecc39d8ecd028e03a2413c827016602bc51a482795be02c45034817920e205c382870b1875205e483881717551a9655a86a4904b0a5c0bb48178dfa2ea2406c28b033633423fbc38102fd0b9e40c8ceb05cd1be618b831b1619041629186f8806300c464581048f3b09f42e3477d885e43a216fc3710dc60e4418d82df12411da62ef81b28e63098c0f38a230f3a10f2391c4ad09523e92349c7691631199e7d284a91f55194632880fb01fe26ea328c99d01fa2c5a0cbc2b3032d17ae32686b71ea1065e33381968b9b15cc2d8808c801b00343284565801a1a4a1d8c00d216d0d660068db2824700340914347801a3f7a0e0c00d03810a5e0068296862300342f5430d801a1c8a180c00d1f910b6e006877c85a3003445b42c5801a23b211ec00d2299063600690dc831300342e640c3801a45e2046c00d0ac9006e006801a809b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd41c0865720c232c44a081c7210215f22bbc38104fe1f9c21181ab0b2e071c0f686068a5f17dc61b450f8e0e1bf461c402980523f0c1448b0d0e2600a47e1854b161a14ec1c08d3905120ee457a8a3516121e9a234c33522fe41ca158cbef187634644f740298a7600a40be421389ba301a077c4dd186d00a67e1853b070234e40778029146a3484287891b09ba301c5a189ef1822062a077cfc3073a002c29d8485146a00a423483810aee34e40778ae5226a040c29782132036186c80b40ef9f8614ec1c08d390aee2bd41ce800b090a28d401484690a722b740bb8125161a2c3c243897b00e244bc15886f309e6101c077497b873a0e0457a87b512f6087c560861f162f1b3c61b497b8f6a121c29c8177024a00d489782b10de613cc4bd80ee961f1e9c3838c07228e2bea586ca3515fd14be23482130e0e14ba109c9eb17da084c5a04b098e0e2aee3808c3a8f4f27ac61b8c1716e6217c5a0452f84d62bea111c9c915c202c4504402980523f0c063828907020e7457a87f5076a054c0628a3504463e1c84a87a719c21842111c38105122bd45814213812a03ec74240298aee3f0c1c08af50aee28d429d852f01922c0c584817d1f860e0429d8d11005234e456e8a350a720e740058177024a088c1098aba844707541c08223225e01c457f452f9f8614ec1c085771a222b747c3817d070214e41ce800b02ee4254092852f000606744544b098f462c162ca8a36960742042c9918495ff136c26e8bd083db07b46324aef87321ee2576cf2b1c7e033476042a5873609fc0f48381054a421c56fc57d04063c4a019c27f03d20e0401941b7835606dc04e4add800a024405bc5bb016d2b6e3318a3c95b33ccc0678ec89593020c8384ac58aaa4222069cf332016034c7224ac1a02e39540698f3e957b066c2d1907280b300bc02c807285630ac4329405980aa016477540ef8a72048489780ef1577196425f452f83ba466c857402983aa00a41134471a2ba14bc2384033836600cc1124ab987020cec1448d1090bb21744eac0af13a9217651c80b31415002e00a800b018a2172543c1eb082928d67e183810aee14ec51a8d1094f729ec3704471991604a222fc45f08e2300a2e9c6e70ba6127253fc4ef09da011a53dca6f081929d643083590db529be017914493ef27dc60b4a6da176051c0a28e0694c7140c32c461fa03218a4821861f209118a630c862920891d7e3af822694ab14bc8e84a53a16212fa528c0531f2128de32388390c2128c60598a30946b0cec7e14a0f89aa136c5e041afa39606ba503c70116f127de3808c1c8aef0a247e14229845215dc11146598a0219641b349d581622b8a4e4c0b3015e28da4e1c29501f63d5a406c339101926ee38689729347268c385870d0e0a30d24cec99d0e1a1c1461c49b589aa305a4d1c9a30e0e1c045d349a397421bf45d1499d974a1c045d5498b974a1c1c5d4498982420a924b8c2db12e12616017840c92e30a0432149578cf61b82014c029226d114e4a9845312b525362cc840c9293121c25f806322f5246e26e8bee922f044411348eb871213bc24586f511d61f1241dc1e9107523ce5c28095136d00ce01991348bcb246c2f24775805e463a2f2c5e512bd119e0aa877487170c541c5409d91e6027400d41bf837e230c07d891688bb119c22e84531299119e4ab84671291247e193891e92df02bc0588ad892ab3b8472c80cd1e8925162da8ea8863f255418f8945169122c64588a3a85ff0bfc0ef4955863e25524b2c19b051641724aac32706422c0a4a2c32515fd250e4a18b0d174e19945c7494397222c3c32f8b0690870cb4421491989aa258a37cc4ef1e2917964ba866512310c7e18f86f88ba717942e9808c91e723cc00d494183d209f411141198ada0462234c47108be11a45eb493fa25e0c3a490c45f08d22f62412c3a31049241e24584c291f70c6c1908b0491eb0f1443048f3a25e104a476d0b11e92423232dc48b0cb51ff600a848d0ff923ae2f1868891d3177441448db89ba135460d48cf80b23c3a45bc1e90502088a459c30108e522c6332865f141d22be45789750e0e25c2457c7010dfa25ba456ca470e022932455c9770dfa25e2454d12f06cd229e4bc870112e5229649b870512f1228e02f801a8b730404451828d03820e0c57a88a30a7616e40e08101058e149c1c189e11a7230946058b6710be2cd2451c8370b7324ec08081c1073a16e209dc13b0f720b6c12a48858c0a191a43fc1b903b921e61d583350ca5211626e8c24821300440038108906f30943838c228b730a24282410182f607040c18523020216e423f8bb28b7305ec0e081830202259c4228e3310f238cc2dc825f061a148c5c18a6f136a2e241bc851b0fc61d1c3a287bb0f1628142dd81ff0de21f1432e8387161203ec15c8325062e2e5441b8b46908b060c29b89670382040471980a710fe0704291854312ce0704719848117ce0c344f08c750e8e1cec422487f861a2e0c53789b5171221fc3f184570e8e1cec4428b7d09020a1475f487f8b722e0c53789b515922e2428d8a5490f309b454f484597ce22145e441018202308a322c32101f632ea191c3230c8a42b439e834311e90dce0498cb482032e5c45289670382060c1b98b970202148c578842f1061040645282730e32152c45181071816) (ReplayFast.packedGroup 6 0x3be1c68b5480173f0c18581bd01de002c5f68701194e2fc2185c1bd00162fbc3838bec837b03bc00581bd02a22c8c14389cd1af61d143c58453145e0c2c4e18b5488a735ec3a0874d0a5a43fc34f8b54837b246c005c4531f8603bc26e8ca709ba06f429d80ef12761214453800b0e62025c2f783a3014e3b7c2e085c50506106c19d83df16e23b2418b8b3e89bb06f429d848500161374053856711521be43f187470f7614342dd881d18061c1c603450da04a3b7c29385c11369137642988af012e17bc29d8485014e3b7c2e085c509ba30d2109c4bd0db106f67e1893b01de0a1c1d1850d037a194c28288da837b002c14386f904260c2c0a881bd13a627c420789a30ef106f63f187470e8a1d2c3dd878b100206f43e98a2316f22d144e1c9a30d311f4e60487d31347197440141bd92b606f44bc421391561f643f187470f76084a286c93b01de0a1c005850d11f22a544c886f909aa2a743298ab3217244cc18581510e8e1d145358a650f761e2c50286ed0d31106e093841a834306840f1481f928a207c20a46538dca14e40a985270ca640942e587fc86170cc4551834d0615262e1bf8335181d25ee142860517391cc629d873092b3439c84a421389ba30ec5118212924327e42e28a44923322d404c88cc903f07c412a476993161c2c3868c3688cf1e5c0ee422982260e54233413b83d222dc1a88229000604ea077c0ef15ae3f0c3b4881f1fe603bc219490b870615a2443cafd0e022bda40fc0ef15fa2664077800b14b2171440f8ae28ed303bc3b4442995f61c1c57b427595f61bf457e420b8b8227a2077c0ef04163f0c13a8ff3085109d648d80ef9f86082c13a800b01de3fcc4439101092226d2443cff300161632077c567115212440774567955a1c1c558427584163f0c29d85671f86082c13a888709ba27ba443c88704c6079c1c1853b08e616ec8128527098e236a13acfc3041609d4474cff31231221e00584dd15623fcc2c6420b84162734105895300162a3c1848bd88f4f171461c473195660b7c556420b84161e9c46589f10e62274a3d3c00b1321082e7e187a912161a7c00586f911d21d1c3b887a704160c244438c0884170de40f3814d12f2238449585c5073a0e4c1bd820b04be0f7c48e47a7801623e437c87a69217002c45590b904c6079c3ec837906f6171426e8c3a91d7058c0be48e98b521f8c55948a993d61c1c4f748a196e61c1c5bb486396821c1c5a1437b8fc60264552420b86f6171437187e301321d043a38d010f2a1dc4105485390a62aac3838aae90a71c0437e8aa88a1f143c55d8c36907b2d0c37e8b448fb327bc37e89f08f53058c49d465387061b9429c839d02a6121c3e485270f8a1bd428485cb082a020c0428ab50ca51a7e34f83310dbd1e9e2868a95181a44ca3cec09710a51da626e8afa8ec71bf460445b78b6e1052399c5bd0b8227ea38fc9d31f8e260a389c26313f91be63bf88cb013223e2368c26304d62ab22dbc5b706cd08e642e82388c5f121c47541ab84e22282011c023035518a631786288d330dd44e142439346090a17cc2f920a919661c488e88b73002c2dc463b8d32218a2e9c4072331167e0f4879c8afb15e431d4311850a0c422bbc3a30ec511ce1bc871e88a72484229446781f6459222ecb4510862de2219c4d515d510a626a8be2855b025c1318d56854b03f45834269955a16f455941ab83562b2c1388a4e835709ac1318a70804709cc134826d14ad002e0d5854b1f86002c0118c2d115506ae7e1800b004609fc1c0839b076a0a9421481ab0066177445541ab8356071c15688aa8853002c6168fc2854b3f0c0058c2d004606da05bc005016e0d42005c53b001605f211cc91111c202d44ad400b80463f0c005823911020b2c455427589ba25da11cc023123107b648680b512b1075601783d0818b0f8401d400b80463f0c1c0853b0512002c57280c5018e054c29c839d076a34f455c81030192075424381ed115d089683088a883ab14ec45781bf12e6152c242845d1eee18847b0400b8a7605f429d8fc305120e046888d3d0046054c29c839d0016075424388a703db152c04f41d5819214ec08381bf114e152c242845d1ec23ddc77a86210472242a0dbc9730e0e25da04fc38105122bd437285270a12409437a85b1150e21e201dc69b0b3d00a686487330449008e01d8fc300521f9c1cd827f03d20e0429d860900461da404f81b70ba605f441e82970a7210a42198466804714ec0be8fc3070200a43f3833504fe2bd40f4839b0a761b4432c803b0c1228d429c8023017a05b401985cf0602105437383670a121c4c37c402387021f9c13f8613045e0e940fb84230356073c0e38d4f0c7224841168ac103aa0fbc26e85450fb21f6c86287810fa209d40118e3c83ab07a4399403b80763f0c01487e704fe07a451a83810a762bd404f83350da206dc0be838103d20e6c32c853902da0a5c6b384c321022bcc2be41b7870209fc0f4809f0f520e6c21181ab036e165c0e38d6703da023201dcfc3005209fc56e87e7070215dc15280bd0076091c0ea8940854b0e6c0f4838121ce0a9467b8367061e11cc2ba85e8854b1f9c19a838104fe2bd4152403b9f860e0401481e904fe2bd43f383350aee1fd456e839b0cb228d401987a70e260d9c108803b03b91e9e29c84c28e27)) (q (ReplayFast.packedGroup 6 0x3fc4ee4261836e23a4005c00b114e114c0db853b115e14446bd87450e961e2c40087a9115a054c19d8ab90e6209844438c6d06a60a1c2678275038214e420d89b3052a0c5c34c89a50cba0b4413881ff13ee224461c42d1973e1b6c20888f4850f002c22f88a684eb06dc00588af114e35ec3a3873b0a762ae4398809304c2221c141833b01d201a40f18a6d0e4e200a130c00b114e22bc29d81b715721cc41848852836f002c45481b70016143c1c184530a521bd432e8d7b0e8a1e2c141869915ea22820dbc00b0a1e114c1c181b7085222a400586f70a9616ec2b3400b80163f0a11ac5270de219fc33782d08017295c130823504ea0a1c1a3833b09b61f4c42b800a89b70984507434791b609861a3845309b60ee41304347899e070413a800b068e042e19d810a868f002c1dc8afe82171b8436f91cb0cf20d1c16d810a88db2ec45dc8a2317a508d626a823484eb3f0c13a845288671a444f04275a29e133c0e0843304ea0a3c19d885709b626f2219d14f099e07042dc8275146210cc147833b10ae136c56844339af61d1c39d828f0676215c88a8263012611b418481e70b7643ec5dc4275a29e28c43ec8275099e16e485c83090865131e26389769463114c26d84d5128e0ee44b14a039462280a533c0b10a8f03942a3816689d72a2c2754a45816202bc5704a07850242324d9ca0716e51c065a0870116890a964d082a4846708cc58849a181f603fc4d9499f8ed22c42348c9ef0d2226c2455cacd07262d2a3b4c8ab0ed11ab629986ac89ef458c27b498f9c66267a41dcbbd177519de3b486768067453c01947fd82a620ea191c36f0645065e0aa87fc804f009c0cb4981869e0aaa200c401141525965ec80b112a524ee2df8bf0918f263c46348778df2254a3cec59923f91c167cd84ab20211bf67db84ab207509a61348a8e859b1e744c089f480b7016c6bb42c1859a0b021efc09510ed08d65c987051839060611a82a707be14ec4c5818084c32e043828bd2846b114c13087c9046a1bf43e9426188a614ec0c18235054e0f7c0a8823504c213544fb431d85b609644bd831c8b9f0bac324431183d225942e78310846b114c15383df046a14ec660898b102d227e23e8885031243ea121c1f104b108d615383df131614ec121823508a51de621386f6882707bc20947638aaa154435744338ec6301a200ca390bee291a1efc93b05bf0b7c55b83df05be114c2148261110d0f7e16f83df156e114c8a78275229e14ec3bc86fd08650f7e16f840115990996132889e85bf0b7c1ef886305be0f7c200883d14ae2c42440c65f13410b7e1ef853b1102291416f854b08a50b7e4538b4105be2d12440c40107be2c444408a4494af453c22941e183b6078483c4a4587be2ca448e8a65061226aa455c99d0a522912452d0230dbd131e348892a87bf131c452837f08a60f7c2948c930fd622a21efc39d0a76232c4f887d905be0f7c14789ea914b100426389b8908b1a445ad470b8bee2e3237ec53902a61c2c3748411173d1b463488b78898f131c22986d10dfa0e1c2948c930fd606da37ec53b114a22ac42288a68da30c2426784db0b722a041dc858c898f1004263845283cf098c0f344c7898e0e1c294854b0dee324c3f585bb036e159e2b386d103cd131e29d8853171a30241bf86fd098e301a236c06b08da03a2527c70d168129163f5899c946b2a7c3488a6a94332f9c3488b54846b0e1c11a452f8a5e301a4fecc090bee30e2385c67d11ea1b62239c70b168508d6649876883cf079c23942338e0a2d12118c14f022608c40b2823504663ff2257c391095d27ee1a6922e93f339541fb8e4c93d300e41e649c3988e45124dac57320ae17c21f5c3eb028a051c70943eb9ed6050c72442ed85da0fac60f48b381d64492009c0131e9604f4703487b8b260232437c8210d19216e00381028f1316d489145718ae20fa21bdc37906f5181624386f289cf216c0464349a1fe21bc3a786b70f121a62176c4d109a62f2a103c73d22ae05642738206856b05341b680fb0a3602648ab87450f16416c18a8295056a0d243ad42038a6602d443d413b851a02dc0f4839b070204ec57784e904060bb430288b2933f1eb40258669031a1c6419d828f03f2166c849485b873e06d419982c51b6d00ee42d8301037200ea252c51f094925662ec864890f3197c3774831890220c2338d06b22311956338818c87cb19541f24659a1d21922019c1e9051a0e0437282c70bba1964177886b09ea00cc65882ed10f10b5628d85c101321f8c69882d486cb00c41b2401980961eb42b983830a461b941cd827f03d21f9c05b830f003205e44ac87288bc70e242f1819e8cab19542b8c5952162095a120c51b048112161c28484832f15c40cb49239246267c07f89c0924703ec07e8b1e923703d411f489b89962f8a43bc9230126299a41bc32106d60ea2229c00b08a621dc26784d5113620dc7f98c0a90ef002c2678876915f27ac38089f090a7300c3808c08908b0dfc26347f786fa17140f3837a88a7211449d8fc30fee0e7422948458016133c422482f869e0ed240ec0fd16651fde00587d38a761de626787f68e0f19f43704023804620ba329c27114e514b619f84368a1b045c08a88d089bb0db41b58a64890b066c4a04453870605fa185c691143106f608b81151431) (ReplayFast.packedGroup 6 0x746ab8a0500da1c3c3cd875c812f139c499914f014e14441c180970dee1c0430183df0316146c07d83750e8e1d1439d87bb0f160a8450282ad0b7601e4398917d1a2208d432e8313020e0ae40ff8e7e812f24cc288914f012e19dc2cf818b0efe146c3a387450f761e2c34c865d22fa16ec50285d8812f144422983791266453c04b80a707060e9414a831701f605643a387450f761e2c15b865d10ca45f437a850b0a4e041c74083b31cfe098c3878805100e1f943ed81bb0b7628142ff8e8b21823a1c74286c508ca15120a7c395029e1e540f287f2829b05341b58093040d24ce1438972849b0d74126492f850242923c4c1ef222e021c1299085210e1e22493c115022e28523a1ca4d0df6292a2d3c9ed0cc6276a26dc5550b4d123e330866318290a8e2eb8c3c8257196c151812a812f025c3a18099091d025e04b809309b50d460fb835110ed248e74a813d1bc1248649081430272376a490ce7b027a376248fc8db0799162e2c5920e922f25cc484c9370e0625e2478cbd109b22f02458c8b112ed005e00b8f4b027e3d72474ce7f02723a4a152c2a51342266a46dc03922d9236628d809517d23472400cb4101f620023e5c7cb0f9e2dfa123c247170115360ee81e305ea1532462c2731183099c57b48b192e61c2449b48af8be6041c0df85e51ed922b648f89330636249a454c1bf0efe248a453c12713110bee0ed82fb19a1228643889d0910f30742dc89f090c7396c3158e5490b33e9c09e8e4490af215c1ff83fd07e2393a42bc9f908060fe481b47d193fa2bf2385c70b17491d867078e151c0a15b43b087d08e471c8c81341058af20412429cad70bee2f62385c70b159920f61b08858901f04a48ae81970aa60f32322c36f0c8920065a080ff13ad1fee19c87068d47064c025866f090e14d429190250dca142421385cd0d4618741f084828d83148c36047d98cfa45b23e9c3390dbd1f3e3848bd08f971c245c047a98df630223d3d0e9122d058607e81608ef71c2457d42bd88f60c1a040c2bd01020d9a3b4caad15621bec559460981d2253c0ac4079850601e42c6c2830b1a05e4505458d8c120a0c57e828312220a0c3b4858d04be26643d685bb06f2024c5718cb505a617e61a285f88c1318243b4c28905062962399ce89028a3b32304c1790b1a0a0c12f891104722b8c4cc846120dd1636141828f15ed143e3e78147028a380a27ec58d0a1d0d4637c8093139909a613483510b8224ea1a8c7a717d9082e4c385bf139505f639989f50b7e28b20a5c9211455019e4c6820b138d01763bd87ad0e8618242e087a880a7055c0aa828300ce006c02e80530296262c1a884668297054c0be84fd09ea052c2a1469188fe192232fc2870a2113ae18b82950cca1fea214c0950a3611ac27543db84d60f6a10ec21d064e0c94214421d8d220c8432f841d043a0c9c3b446298aea1922311c6290c3e188c31a904c85db0d34677400b80160bb2349c00b0d251ee60058b6c839b002c0e64475801611d23d4c00b12d11da6005892e8e87002c4a5470f80161c3a388c00b0e21138600584e08e63002c55f470d801626b2380c00b16011bde0058b528dcf002c5a746db80162d72366c00b14491b0e0058a168d23002c5cd46778016297a32fc00b1671182600588f08c07002c53445d980162a4a2cfc00b1511139e00589e489b7002c4e2448f80162312150c00b16ad0876005896a8377002c5f5419d86f2203a0bac3330dbd03ce4d786fb16e501ee13e807b06a207a48398d830b3e06d41cf86090c06135416d84e70f720e040ce821d09b602f407985d88247194c4dc40f383ba06ec15080710036048c24780f3020e060c0ba880a8bb305b44fd86a1038213442698bd089b70e7c13e807b06a207a46c184d505b61ee41c0817a833b09f403d8227033a0e7c1a881e91b06135416d87b9070218242eb859f0c9225140bd8297091e060c29b919489ab176476944cf89b61354267465393e21bfc4f7424797a21bfc5e9407b84fa167c0da807b226a091c6184619898246bc26145d78dce1ba404645b986de1d0c6a345658a4615922d6c00b186516362c68a0d0cbe28422c6c66115b5159e2b387cb205e1b0c82945678cba1adc3e586cd206111ce2398653174114ee2188fee8a53002c5e640d381a6035c06f8df48a23002c4b6450f9162292222fc45f1689136e61d8ba90e0630da26ac6ff0df62e92267cbab0e1230e2239c27304da2aa222fc6ff1685114e0058b3c883b002c20e4429801624bc20e8b0a868f2f742df85bd15090c2637f8c1a85bf1c0c52342d18516175a03cc00b00f22422143c00b00f1098604a8bee84673f1c60441e7940623620dbc61905a506060c0895d04da2a5a0c0c27304de23ba085c66316c502d646080b51171002e0058181021614ec33b899d036e1c344dd8a4f13d61da42d6851106de2fb42dd8437012a1d1c3dd8a05180506de00581810216267c22941818302114c005810b046606dc8b181e6846711cc58841b78216002c0c08232821706040db810b1fe6002c0f3c4d51665042e085800b10c506de085800b0e01042e52b81810016114c3d481b705be20f426a84cf1666042c0e041b79426002e29d8183036e002c7f9853b15721634005838308a61bdc2dd81b71fe6098463684d513ba079c575427581f6))) (q (q (ReplayFast.packedGroup 6 0xc8c0ac82cb17821d1c55a81930e76162202ec03b0a5228a44a389bd041a1f3c38c8b1d0836028a01dc05d1452251c540803b179e1c0c0e1854b17a500ee5dc8529041a14d41d28a811c66091c38b8bb1128e02c46268533081e115c3a9871d0eca11242fa83d31fc600ea02ec947150226f42948537074a083402e824717a614743818bcf0e2e2ee45d88c75012a1d1c3a287bb0f1628142dd86ed03462c7434c807b16a220b45e041a383460a7c4b8407b97a60e2c03d405d8a5238cc1c4854b179e3e0c3e7867500b90abe2ef869080f701ec5a842ad878e08f2150c6c70d9e1af48294287850e1acc3628f7e850f3df435d8f84849f2c4c6de8bae841b08344de424b8e2e2ec2106c24b179208345e9808d179e0a842948719163a0dd407d8ff31f8a2bc45c08a810b7609bc4a3809302b221b4322420d9792093c5c08287163a14a40bc8a29041a251a143c5291b8a1d043a6817914520a1c4a3424f8496251c3818bcf0a3a14a41278bb90a6e1c5c5d88c111a310a5e3e3804a852705e4294428d82f228a2143c54f1771083608a853113162b444c9874f0e7a08345e987c9054108364c58ad1072e0cd447f9165150203d4144820c849f28a4127836f072214a40468bd304ee2ec4290871709f22ee4626874f0e7a16a447f8089055e2a02127c36f072214a41278bcf08fe2ec413bccab1771093e1c8827303862ee465a870301262f4c2a58a8084970a4c5e842198d562a02100c4ef2445072e29a82e0831b06343d7405d879243a402e4183859a246446a408d8dd6184c0468033131e1bac309808d006638cc38c852303061d243d7820103961b7427b88350eb218fc24488750f2e3f9a100c6eb0c26023401985231061072e3758613011a00cc0c187af0b9617543a486d910c20f2487b81d50902063e4a68c4683071bac309808d0066148c33a867302f614dc38b82190a8505d63bf89c101262a12046c333011a17542e582c50dbd02360ba808d229e190423f8182811b072c04687c50a46063a046c24b0402071c339834d06960ccc04682c51995092e0ba824b0a4613240c1424ba04a060c0ba85530c822bc410c42499cde12ac73242018cd218ec27786f08397190c0bac6eb0c26080401981cb0baa172c1628174839708040e5818f0c9108060e585230a8614dc4c7817a839718e43758613040200cc23f848115e2072c33983c88403072c339863915e2080423f821989020f22100c63d2066060a0e5c639038f45f43d781828387070c3818bd283870a1c1398613074a1f3c38c8b1d06d60c842578101090606a20b4c11122c1029630e89490f55028e13680930596191202ec6730f5d00760e7828d05e6018417290af0396071c0b4801d06be1b941a983630dd2175c2ba83bb077e0f0c2bc849d00ba42a409490e705ae02943da8201037e23bc47b88e50cca33ea02ec1210aee1924303403f892a009a00ec65f039e05a4206828d09722c540e78169081a0a3400e82f300c204a487390a92156457432f824909720b940e381cb215e11c43da817b21f20cd419d83af06ce150c0c98941049e148c8689145037e191c2f2805d1f01007632f82f3039e05a42068249051a12cc25c82e50396018485781c30496007401a80a7226a028c853807f0a12147c86891391112421200ec28d02d2073c20684b909660bcc124865f0496018417290af038612f41f781c703960a5c2ba816d02f204dc00e83e3214e17b200ec575026e02343da822f0c2606a42f881f705da312c32d833d086a19ac3589145037e00743b0803f04ee3c643c28e87057e3bda01fcef11ec63d4c7b3803f0b06086214bc28d02d2073c20684b909660bcc124865f0496018417290af0386072c14b800902da05e43da82430a12148c4448916852f0bcc03082e503960a348578121038608f414b86490f11092e1de8521085a0bac8dc823c8493054c8ae824a848710542da824282d3073c1568168834f0f3412483ca82d342c4294828d02d214e40d384bf09de150a0d3c169051a14e44de81a7021a0c4c34782c705d21e3c39e85430a16148c28f881905de0cd419c824685df194468a8b1a858f0bcc5a84169937a0bcc030828d034e0434163868f097614a45a8831305d21e3c3c9873d0eaa0bbc1ca8169070b14cc5dc42ef8a86148c28f8a270e562882172c1cf051a0bcc03081a71b3a16742cd8857058e14e425f84ef0a72150c29442cb871a2d42163c10d062604a407884bf0a5614d436686e70f7243fc3a8879105ca0a5434942b98c3e188c318862b203d0ab68588856851b47cc0e7840d051a14a40e7840d051a0bcc09682ad0a6e0c1c0e042ad825a14dc16182a189962f02149c4d317910a360e7885684fb183c2bc80c3092e10441e64263a2e6128211ac3a30639081e0f48385033609f42f187291a9d07fe6de90831121017e02f862683d70c2460c41e59682123c61a8665182506ee01986eb102d06464ac82db0c8d00ce0198182831702141b340b7a20a1ed2019c5ad0066025e20e8510806724cc04b803309ce0b1c28582ef0cba114c036cdf30d3100ce499809707060a346888313058e142c16582ef0cba453c05b80330bba23ac28883a50d861bdc380870d0db61cc41ce818b012a03ec1ba8b6b0e8e1d14149873b0f761e2c18782b903d6064411380a30542) (ReplayFast.packedGroup 6 0x8c215ac38d0569020e041881e87af2fbc37f8bf087ab004442d43c38b221a3213ec535109e45b42cc83e9000e09f21dfcf271dfd08a62998228837706ec42c43bd89ae00ea1a4c39502260ef42718348877b01b435b82e6874f1f1442086f0873f040481281c0873b1a5c483438f895612a47d143859f3212b480a436783d20e041cd836685d30ba44b9437b8b6e1422191c323114a0d44370432381d60c8a1afc33317fd0c8e015809b0ff6040a094c0eb02520cec59d8707013504a6191812906a3099c23d8434825303ac81180630dbe0cc40bc812886471b8419883370633041c437851f0c0901ae035803a85e7113401d40a5a10e02920a5c17d02950bbe7d4813d1c8d0bb61a88a8e85d7121c27f850885d3256c2fb89108447088c0f688dc85cb3bcc09c8f00820b00bc08242e18022001c08182c7858e04fc28742d78ef62b3214bc29713710b3607e8b8e859714bc57d42c78a1e04e409e8e088377051c0dd42bf857e04e40a18e1e858b384c09c8e22857f3d3c09e8e0c856f118c01d429781fa2e4a146c70913dd093660980fd13cd087613a89aa82b7146c210815a837704fc70f412f827e388a082d18f020a0f32001c003219204442128b9e81e30f5401d40d3873e095412b81ef1ff6093205fc34f181d02de07d80fd14b9028631483d08067134c2658b8e801710ec0054021850a2212005c00b007611f445f400b911a1444142802107de0e8c050800b216223b420e84668017184c0198511083a0fbc41d852500160fbc375883b090e14e441f84bf164a1bca050c021017e47a203bc97912ee1bfc49b403d88fe197a010c28d004205e4005c3ef0015008614683ef0746054c1428021043a0c7c4568311016d008614683ef050a0f941d1815301a6144429b847f02ee208401e812f00e603c401085ce807b0a341d180d30a2214dc0bb8821050a2d3408084c70d5211fc1f783e50c26105c117803d00aa018412981e9014206ec03b8297203901de1ff8e531bd6110c03b8474852f40ec8018ee107aa0f5c78f41bb9e7a3d141fa8e0081a70a341f782850746054c069833d0622107405bc53708fe05dc5a68821014202da069c28d07de0a141f283a3037614dc23f81770e42034a0ddc61303750a3614283a31ac6197c09283ef0ae20a341d18d63024a47a213bcad901ae037473640d381a609da149c1790cbd0a3623f885684ef402c71c83f52011099e20688570075093e31483ce8497018c31342478bee01e2106c0831145017619e81da807700ec02e8b808387049c55a883f026241020cec535090e0fcc0c9411da136041a02ec52902f2251c294824700ba0474719854b0386083208ec9bd023a28a429482470f5a16ec1258a8106f2024c86b888f09c60e9c3b6405d848e017408e89bd0ca234740ce8277049d092e123805d023a26f41258651033a099c13bc54b14fa36f452d424b848e01744de824b04ce03ec58e4267823a14a44de8d1d033a2b3c00c8a788497091c10685290f5a16ec37285350326109c5cf858d0009091e123805d1639091e4de811d1b8a2f4a02ec05d023a26f41238947178203f42a48d1d1502152c5d8424780ba26f408e8bd30e562f0202ec24706521c1c5e882470f920dfc2b4805c848f26f408e824701ea34543e48bd2848f0834294916d0d0219f45e8916d0a6a092c8d58599048e3baa125c535109e091e8ae81a70e2e0172052c53521020292048c09107662ff462a80cd1e690476294811d0a46092c3f587c911e108661358580823b08645e8805d04ce0a4c08e87470f761d043a68529041a28a458e819308fe251c1238bb908da2d447e38a8110aa2b42133cbc1043213645e842198432129c10642658512066c886421984320a3429442198e821d340e0869f04322d42125cb1d023b0834294811d16a21d043a68179043228a2123c6cb1771047634f811c8387120c0c9411d97a214a40bc8a29177204744de83750e8a1e2c3a0874d0a522f3c4a386fb01f60c945488bd306860a5a08ec9bd06ea1d143c58529023a070c106853502f21c5c07d869f17a21984192894717620adc1a182771451070e08e890b17a504760e1811d011a2f4a08ec1c316a20a544de8375054e1d143c5852917a20c6442f811d0ca20a5c5df411d97a2070c5a88529054e1d143c587410f1a26f428f811d0d32134c32e804b178e14d4243916d11b6247c37984c10206154c15080a9032d04768a7847f02f2064c513811d178d070e0e18b510a521d043a68179048e2eb450e86cb1271091e411820c838726f45a887450f161a6437685290e8e1eec3a0874d02f2070c10cc38521fd070e4de88d3143e068e04a8b68829b32c4902405d80ba2f3a03dc48722d5017637d8bd280770174309803b0a520e94847820d15a2251c29a838f0f961c0c5e983070e322c745dc84830166152c54082650eee05344de405d979e14a410685350e2e2ec44a3803b15a2099c4de8c75012a1d1c39d8d57177100ee01d816323c900ee4de805d17a60834514803b128e1bfc5e8807b0636106c5a8407b91fe1cf43d087470ee209b4294820d0a6a07dc10c8703068a2f3c21e824a80bb14a4514803b128e09b429189bd00ba2f3c0468bd1064e01ec58e83870f8a16ec0518cc11761028e3ad834506f501ee049826d041a0db429480fb0c8a)) (q (ReplayFast.packedGroup 6 0x113c0b280e30e6e1ce43a6873d046216a41198afc84631c7c4cc416591d60544140847f112a0bb20a8c17111d611fc05f806b089e0e5408981650e9e1d4c39e873b01ce038c210835d05da0ac40a8836113e226644d586e304610d8604a8bf11b8a2c8a1aece33011a231a118c37704610a060b888eb08fe02fc035810393622d542378b5a817f05c425180bf084208a40468976817f058c05f80c711d611a423f80a70b0a0a041978103028e39b2140c163017e031c475846908fe029c2c28171065e0a040818e6d028a162424e4103865e02fc0b1817102050a06475832f02c602fc063846908fe029c2c281711bae040e201854517fe259a05fc8eb08d2161405d828f01a6128c47585410a7e11a423f80a70b0a02ec147816302e202fc08182ab06c2062a081c06920d6439c3fa81031241062e1cd828f05560d741a783630316190c874857509120a0205fc39b0b0a11a447580bb051e058c0b8858d0ce2365415581cf017d163611788eb08d211fc0538585051e0e940b886131bbe09e421087830f361c42251c8eb08d211fc2c281711316029c0b180c7066a128c7368147028a12746eb8589a37e398a251c163047111a647584690b1a128c2c4459387020a3c0b881e90051163623f817114a911a61c0828f08d1161614780890b0a0e04234c4690b11162e1c0816310d620a431c84468b1323ac71988950453256c48e88cb12f208a4495458591d611fc176414f829e1d0204cc9511192026447b4231852a0c5c118458389a6070205ec0bd187d07de04981f70f790dee3818b788317062c1bd45818b7a25ca1c7cebb201603447924385871e0e122bbce9d027e3b322b5c41d00762fb22b4c5e5015e13f22a4c5bd17bd151621082228a731bb44ba452f8b2244121eec3dd181d14b62588e168a5327a424f85278aa2082c00783e885673dbc159903885bf0b7c526452594c21f2454c450f8b4e26a227cc4f907ee0ff472844f99cb60fe481e418b8316142227bc2a5020e250c7b644e3863616e2105c553078a1052033c06713221704105436d86de0db44c844e193b603ec240cb3101fa26a205bc0b713210b3616689b6865b0cb433e8f1c88a305c4324444d82e2191a20fc51b0fc634c420f444784fe0e6c0f4838115bd110e212849e88830e0455143dd8696474a1eccf470c623d0217bc28b014d09460598772841b0e8c49740d3865e06d406941718902197a028c05101ae023e37e84ad09523eb2028c051095a12a478140519e7a12ac786404f8c52444a024cf3909563c12022c3f907fa3cea021c655012d007e28f84871dd60834284401d809e389c00e813d1f1100767e8801d009e389c1fe83b9028622cc7a9401d809e389c00e843502863d4a00ec04f1c4e3f542b5801d028e3f2a00ec01f1f9a018c0278e2707fa101400e8fc10086161c66987d70fba183485f920b02860b647a9803921b2129c22884930155007e0278e2707fa182c69380450b0a050c0a38f531f96334c3eb87df0c1a44248b48ff5089a0f747eb84a705ee1fd43f78b4d025a3c447e081710092111c7e980b321e6023c24f801f232e3a9a027c4f7080e3f347e8858509f208b40278f5302723e2412887b30fbe419c271404f87b23f4402786c90d7e3f548c88fd6809f00bc028868d00a213dc2038fcd1fa2161427084f9045a3e2402787b1217e1144249810680a30f6427b84071f9a3f442c284f9045a0b247ea856b00a23e2402787b30fbe18c41f7405187b20b247ea84f7080e3f347e8858509c213e400e8fc100a20f743d987df0fd90f6627b84071f9a3f442c284e11f9604fc36a81451f123d4c12880eb0f6242fc22884932249094627084f9045a13dc1ec83dd088611040288f111fa63f0412890c289c313dc27084071f99138627c84a709c202e227cc40b09ed0bde25484ab05ee3f5a27bd1991f9a0fdc7e844ef8a6a2e7a273c02f079a15447fb44e38c621122270c4ab178a3e2226fc20103590bde17b8f8889af161c17186b50c9a1a543f8916f0099115622b845512e513563848b8689a33ec43158fb88993199c2558722898f10f44b944bf890206a20b0c161121d12f60bc851082c3241445c890d1202058447144bb886a0b1a25cc591223a225a257c117124e02cc4ff44a581a2036c6f844a192a623e446589110fee25e224ec13f1cc9125619d832f16e9123e37086df08f2191a0a8c15110d2203223ec7d50dc222242d784790dbd107e04c85c5083d030e06184a488f3193c43d40c38b26030a23ac421077a2e3a237c0950162115c07187370e721d3439e846d8a5a2a42233cf4f09563dba232ced509563a62231c4ad1d2d01d601783cb0a3e01d222dce9309563af213ec53504fa3baa22cc5ef04d20bb476143ef87de1682229c3ef08f111461f784e087bb0fbc1ee444d87de44a21ecc3ef07b111261f785448077119401d443d88b600ea216c4590075109e228803a8843137c01d441d88de00ea1ffc3ff0075100e268803a87f30fe401d43f787ee00ea1f8c3f100750ff6201803a87eb0ff401d431d8a66299a176c6f905d90b5e35882d685030a1418e42638b0e098a0c8c281032108d6142823487e70d8c41e41ed948a07b2132c33504c90f967f787a6809301242c543e3851613521efcac31155025e360809687271c6404b42318726) (q (ReplayFast.packedGroup 6 0x8562bc8867079a002400383e70c2a16b2013c3f51cae319c0128027000212dc0ca85991c2e01941f48007034d065624884250a59009e1fa8e5718ce00943268027092210948588e35030e129c28f85090966135c7104187873e1c542568e20804f1b246338025219238b44258493004e38441f3851f00cb14a487a4055880601940c38195207e0fc402a9046832b0fdc1fa903b00ab00bc396807300aa13140e08499073d061e0c38e5307ee39720c3c3f907fa40fa032c42108060194034806b07fa050c09e861d12ce3eec7bf84a300723fb40c386f10426414c29c800080cb1084032851f0ba6187472e8c710a4e000c21784311c5e42c40008deb0ade065471b90c50b0e10fa032d21f08060704080853f00ca187410a88508a4f147c6398c711096144424389490a12149c423461d8c3a411c1fe8e588c3b0fd41ff8e5c8187030c0d8460d890e03b2184c30918390fee30683f907f5183671d83f71c7d182e2de8b868c0b12643e24603980e18062698bfa8bff18a41e645fb8e0630222f4c5ed0bd2083c18745e3916e0d2c50345e180e6015426f43cb81f2064c1f340f9879213ec1e5855101f2099a213c43d084e254a02cc51f00b1177e41389728bbb147c2ee45cf8b9e2fb22eec4f10979173e2e78bf08bb3147c25e45d58da62ff22e7c703170d02d605a88b4898f11845f6442d885a131a0abc49102ae41ea236c1a30f6e1efc3a6874b08d901ee28f807a8b6f147c2db45cb83be078c1428e288b6f124425e407b8a2201ea2d7ce791e86036c6ff45ad8a3e125a18cc3190cbd0c36186865e831b063432f42818502197a2d3d09d0cbd030e061865e8b43460432f44df89be197a25fc4bf0cbd11f623e865e835b06b432f407580ea197a277c4ef0cbd007e00f865e814b029432f41298252197a1a8c3510cbd09f613e865e820b041432f459f8fb2197a2cec8230cbd0c8e191865e8b373e0c32f419d833a197a2c9c7f90cbd0abe157865e8403080432f458d91b6197a0d3c1a70cbd162e48f865e8397072c32f42c38586197a2c4c6dd0cbd06a60d4865e8b0b1a8c32f42bd857a197a183c3070cbd15962b2865e8033006432f456b909e197a2b1c80b0cbd151630e865e817702ec32f4543a2da197a025c04b0cbd03de07b865e8a831c5c32f453f8f5a197a29bcf950cbd14d6719865e8a47158c32f4521a272197a28fc5350cbd144628f865e899314dc32f447b88f6197a25ec5430cbd128e2a0865e893f14fc32f44998a46197a248c5210cbd064e0c9865e836306c432f41cd9f5e3edc7d181cd1e19094e1298259210a448a247c6e500ed122618f84c888ff100c08042df85be286a15bc56b056e254a234c4ad027238521c7c65f0a6a007a0a7c37d0dc60c5c14a814f1b8909de13b838e883f389406b80dd1e1a354c75143fb87fa404a1ebc1e303ba1b5c52943698e86291a1b2c1431de50d86035860086bb352c2d4432d86d2056218cc48d03590c361c48f830f8a22743278906856f0adc2b5897282ab055c0aa801a85630f5c5c3420ba1ea0f34105849e839f073c15882e789b2258a158c511097a238402d81930453134c4b341cf82d225da0bcc3310e0d05a6114833102d23fcc0e7897312a6146c4bc837d0b7a05e44b38f1d065a197448e82ab8ffe1bba0bcc953039e25cc0b48ff30a2208a44bc85bd02f22384198851b0a62045415587e712220e5c1fd916512362472155c0a70bde0bb439985770252100a0b4c16912561a7c4b382438996258a114c1691255073e0b48511051e073c114828104f60aaa114c1cf02d208a412182ab877a2492121c511051e21a40bc82430c92190c05f81830175090e0e78869011a26d44014229839e0a3c04681690a2222242dd8229066221a44da86e08453249448981ff1251073e288828f011a05a40e78171111220e487588691255073e288824302f202340b48953100619e40e7822911be235c468840f084e21a420f88cc84530a3c02d8164839f0234198822911a105a60b484bd12a6073c121c3370e0d073e47085110a3e0b6428d8395022624742fd806d05ce259c32e868f20c60c64427416992c6073c19b837f09261444121817f06aa05a4140c28f066e255c23e4243839e0e4c4c58911066e0dfc249895312e608cc1328289033619ec1b2875e8467124447c41cf92a6146c48e89a300d9062e1c087e7076a0a3c06441659072123a0a8c70912e504ee37d897282071dfc5418093137d016e14788eb08fe02fc08180ad13aa04ec02d80d305da02ea069c2ab04ae0d3c0e7886a80b723ac23f813b014e02fc08189d5073602b40b8806b051e2b7429f854108060ef4069800f000e090c0a880bb1882016c2848921093203b20a8cadd019e0c340ba8c5321a5034e475847f02e204ec08180ad051e02fc1de84030a8214fc06989d500d62b740b1857102a2033c186817518a6203c775415188fe05c405d818a827723ac23f80bf0206164c4ea40d3851e23ac05f8103016211fc0b189650472274c09d809501a5040e0b888eb08fe02fc0358163089e05440b280e30e6e1d341188103046604ee09d87e684670a3c475847f017e05c4035844f02ca038c39b874d0462040c0a880d38176034a118c395127905960a888eb08fe02242c582ec82a30a3c0a882810bc205c405f806b02c6) (ReplayFast.packedGroup 6 0x280404a897c8233016c08c418f831e069a0c8c05909f5063e0e48089007a05c40c7802f079a0f8c0c841c9834e031c0b881611cde0fdc73941a782f6016c4704191807a0bb20c7c17100d6031c6fb80c702e201ac6fd817107ed05860b8803d00d6031c52a81611bee0fdc6fd41619886311401e817100c9046608c8171007a058431e86392192089a0b0c11902e200f4035816102ff28bc04a898282c3375c73b828b1cd608dc73481c90e5a089a08cc03d0306029c0bd828f0e2639aa084c3cb04cd037660e8c170e062e4a06dc7d10e060dc46018af704a20ea206bc403038103562bc868a81a3156c426839c819f117c07d8652811f2e3453b89b9174a0b545c3405f925a254c47c816112c220ac461403f988e434200ec51d05550046008801d051e0cc422886e10ae611f200ec01d02e20144161401d802205c419986e10dbe2ffc34e817b099215044e1401182e2004400e803f0b3a17640c9850b00be023c2dd8451119624ac12f8193011a033c49a8961071a138a067c25f0b3a254c1be85a90b8a1cf43d080b90516239a05cc38d13c5023e008892b011a00444bc8171007e1764285801d002216740c9805f1196340432e86e1126e05c401f81930022258c1c583391239017e046828f050205a422881bf1176232445e88c30b760ddc2754049949a14cc604403f802202340b8803f09920b0c12181c0807f0074008808d038225e449588e112061d3c67888ca803b00440468979003a00fc0b884c9097a0b0c1498011011a24dc465892b12c60e3418d84cb071616e40e0891d04be0a7c228844d12b20c040068a7e807f00440bd8893004d00d628e8519139900761768541077613240bd828f08fa0eac1d7817e802305c40088035003a147c2ce839d0322029c01f80db02e2064c0838339096d00fe01a801d02e2101c26f40218576041a00ec035002200843b1805f050a1504264817100420ee404681c108a211340b2889f055e10ec863864b06721e5c00e87b5011e101c01f846501ae092201fc0cf01ba012200ec44d02e202340e086b10c26439c3ce847721c2007405c84ab007e0374249822d056640040fe8118807f3b6c755803f1d0502e635880b901ba3a84747803f1cf502e63588467045a00fc7da401d8d6200743ab8139007e3e82047c7b5080e1c1422d80d1077d017e008803500421d8c1428171011a11442268add107222142f882db0bae311c32b852106ce12f4028c4c902f500860b886d90042311c028914505ba0d62028c08d038205c405c843b050a1134028805f011e0e1406e80d50952118a06acea309563b72028c7b5080e01441c2402182e2008201ac01102e21fd401a812d0992150416180d50db225ec4e140d58ec6069a01ac7f502e2176401a9023130a1484142862881730a14228403582e21b640c9859d0af207548a28035050a1ed2008c08d02e202e400886d90af2063c133810901aa069c2ce81930fa61a2c1458f871022190206ac17100221b642bc8199039603520ccc0c715ca06620d3c821025a066629084c909790356046817100221b642bc80d5188e0f042ad87d30d1504260b88b05089903560b880110db215e429084bd099202e419c808d038205c405c8011031e099c36c857903320ee4345855b1f0e0fb4320810916f6129c25682bf099603540d38dee833310d415f819901aa08e46f740d5828603547764199827a11a20c7c6d90af205c4100808d080e00bc0d88521038212f4264812d018e01440eb8384823315b40cc90cd07dd0046008869b02e204642a9857503f50466008859d02e2064c34d8a3703aa0f4413380350072408c14580db85da2482008c1710ec600442648541058607540c783d08023461c22681710c821d8c04680b90dae1ac409680c70472075c133894d0d5e0fb42af864b001e00443f485af02320ee419c81d121c20afc06d803f094a399a06dcded01b6398a08cc28b0be102e604686b102e2184c36f91cb0976176425e81c11ade1d8c8c38875099225342cc8165025a031c0e980b90472012408c852d09563cec791856d04c514b62558f3082333c0c7858f0702323bf225dc6df02e214442488a7b20461b8420384ba819b265c504890d15aa11bc570404587f20ff402280cd1dad14a60178f588a4f147c30c44f98dbe4324270c1df03c60a1489d44c78e4e172a22bc45700ed12de2ce84350dc1129e253895501a2036c70044a79bd6050c74640bb807a060c05d40438086169a24bc4551806125c22ac455098e254a24bc95b08d62f62249d03709563ec2240c4c902ed10fe40082150e060a921f8c821015500ee2138bd90076256a1f3c4d10c4a3eca14ec107224a0dfc14e421d84ea207410e42e3900208542df80b6842b120415380ff09c1079e70783f71c15069e4b781e6816b05a405a410f821e259a0c3c5f7133104d67bd86331ec901363688c3a8003000427c402782d2232a012c96315e2245a000c1a7004e36d40c390b1200a124401283ff208610940ca8001009a1c541cf84ad1f7101362c780250a3e14242598fb905c601343b38799026a17ac7bc8fed209d069e0138db5004a01961f3851f00ca069c004800707d218542a883c9092e162a0c3ce5b004f00941fe8c6707ea395c0138e5f1fda384410a8491084a065400081870a3e142425981391c41))))) (q (q (q (ReplayFast.packedGroup 6 0x99c0d8850109fe05dc24f84a30052000c02280b7031e1b6205bc335099d011600181b1091a140427f817704ce127c2a284a30afa438436c82a104ce1df40008195008a05940f3404584ce1df40008029049a18b41fd83b3087d000e13385450efa05dc24f8003098a128c29f811d1092169c2a5817b02da099c3be80010a76065405b83f9008a06fc7b840b784ce1df4000853b1c56379c0f38205016d065613380290c4a0ff440081e6831f0ce42be4177831e0fdc0bb418f98c20fe46c8417787fa316208bc11717da25cc04a89ea822f22c408288f304c20a32082c709220503c608a81170a1a27cc049897e81a705dc06980f1020207041c18104830f040402581c082ef0f4c014826681a7034c078c0f100e905961fc8f70821711ec2db40d38202453c0e040bb817605ea05fc029099900362ba800c809f013c13585e4809f097c2f2827101a60cbc05f810b0cc6013c1498a3c82170c4c24a8c19155e2be414a8dbd073607a43a082930fe613f205fc6650df62d84573839b029e0a4c51d404f8692042a01ac04f006a2fb405f818702ca0a4c1d9818f02ee065431582b7205a051409f8f79064613420cad029028a051c09f8f7310c60654268418f817e013c0c38165076600d45f686250c62063c8158145028e04fc7ba8e5707ce065619191be831f00d405f804f052605de2f7827f031d013e027895282cb00d40bb404f806a2fb40b280bf009e0e041498c6d031f00d45f68187018e032411c885307b1013e053803517da2a3c1388458806b061c02780350326160a01ac0bf030e013c14786490b762fc44e68be3006a0df4395908310f1013e027801117dd013e05f828f030e13340c790c903ba078c027832f08ed063e05f828f030e1dd4324404f92a60a3c02787b4817f0ac405f80110b9d02fe2e78403017e04020c3c0290b9e061c1498a2e830f2fc44a9818700522fb42278035139a063c591819516aa259455385e7151d06566e287410e9a2594118418f831e14cc5ec418f866e27344a9818f02f209ec5f1872b0e821d3414c8078831f2d54441870717c505f62f780a702fa060c74e4187805205de0b28bec82e33c1c3198efe82cb2fbc37d8bf082c311bc0588533027a059a097c46b012a352c68e41119562024c4f7410f8a7e16cc1d840f994322fba069c50f0d0e22044d340cb93d6061c4e9407580ea136426980cb0a222fda065c0290bb22fea03ac029180e004405f807521fa0f2c26680510a8101d6603802904ce032c161807509920f140bd828f0676059205fc0110052064c2ce80f880eb00a4100801100ea00bc21a80bf0bfd032e014801104ce00bc127860f017f075c37040bb8992164a039c393020d015e02b80bb005a015c03980bb83760ffc1fa8e4680e7015c163840305de0fdc1fe8e431c36315462b90b1032a3fb4718805509ae392a02bc02f00e601641e785d32232183c2628057156a1b84562405782f600bc88c807300b2183c201842100ae074c1de829305060a7451f86e103da0b92039c403005e446402b810103820a4c141804b1fda043c1724057805e01cc02b81db21920444248805903820e7c2a587c903c10266149812c811b0d5c4174065825e392201ec8c1174900b6241802982e200b4014806b077a258a014c0650052128c0b8803d005a01a426481530132121c41680bb0672023483186f307aa149a046c02900ca02644168171007a054c264802d00d2128c05d808d0672121c33586790dae252482081b10f5605b40b788a707d208d405f83d70c86084429e40bf807a05c4016806b04be0a2c25040bb890e472c36f86e10d3637042eb8a7522b213e416881ad098e09f204cc02905260582032c029052605c401e802d00d6128c032884900ed01960b8802d00520a4c01e806b091e054c03290c909461324035806900ee1f24201896705d63bac17e84e0805b00a401e8171005a0a3c04c81d7050a294405d84c902a6174c0c8802f0202441403983cd02ee003c2bc84db06aa0d2c1ad83a10416032c24440bb82e200f429486e0813305c401e802902a600b404c82f70391026614582ec80b7026405f877f0126272a016c0bb005a128c02d80290992054c01e81710806040486481dd01a60f9421c85451dd6121c0b6816f22760fcc284820d031e20cc11340d382e202ec01e802902a6029c17681c8817f02643bf8a8c8177016c0b8803d08060644080402d8946016c01484c902a600f40b880bb14aa3fdc90f8059119e1e8c2ad85510ab20024016802b0c86105405f85090966072c1a58357045614f404686f50d120a9c069803d034d072e0b8921f0052132401e88cf00123fdc2ac841502a6295401687a30c8602fc28484b3005615442ad8059216205dc52885e304aa14f41a7808d0dea1a2415380d3034f0bb447440d3811a05c421083bd08ea1494136895e817f00f4372835306c608ac29e40bb82e242c401e91a080b70a4c014c03d02e202fc0bd828f00b6069c0358add005219c452a80d30c7206cc05d4029839607a41c080288397029c0c181c99bce31041fb80651bc505860b08100831f18e431f825882c305c4201411988060e7a05fc11902c202fc0bd416182f600f408c81cf1169046642e817b02e200f40d3806b031e031c0b0811909ce375a08cc1a700b60584063803d0232) (ReplayFast.packedGroup 6 0x30dc60b89eb0a9e3fcc3a78c390e7a0ee468c8bec81b301d4601404d807625cc28f896709a6100c0088976807700ec28f8967009a25dc20184cb12c6232c02883b902d1013601d851f045100ee28f8051099201345fd8a39022a036412f827104d62a545718381154e31b401d8845180d036602680510a3e2fec4e9849f099228e408a80d901f2056c0db8591025a09ec594868d01f63d820adc613092e0ee420e40f98a3e2fec071c4cb17ed0366026861301b2125c20e851f17f6132c1dc8bf681b3013402884c914720364057807881b30134028851f17f6274c2648a39022a14ac2a3809305122a52026c05108c2036405880e301f2045402682890a3e13240db811b093e3ca207cc51f03ee2782026c51f00a2036408a804d04be038c1c080b1099203e412f80510702147c2648441025a01442648c6d018e05c2071c0d90a3e01440ad80e304be09c41358a9f14b2153c1cd898b13221d3c2828a650e7a371455940e381b2118428f84c902fe04b40718187022a06de24f8f9a830f036428f8a9f13c22d9c1ca819482ff056c06c80b108c201440f6851f00a21324819849f03823ca408a811b1f35056e28f805102b60e0c0e084d301b21184558827103e9056e07180510992147c02680f983a20152071c05101b202c423081ec81b3013423086130a3e014426480e3045e036402a81e700f2014430980e307360732071c4c9018e0324200885d03d50366028833b0a3e1324521840301b2132c51f40d98992260c028870707723fcc5098a2f02fe293407d840f0b7a056a026c04d00a21a3c849404d830e06ec0ec81f70a9e1d4c39d84c900a2147c0c3820503760e040ec81f703ba04b42a787530e3a1d3c39e811508c214ac071806b036e03e42a5847b009a3e6c06c85a881f3014428f81d101f106de058846d012a06dc3b241f78a3e13b40e0839f0a9607162dd846d17cd038e0ec81bb040a061c05884610a3e14ac1ed846f01c602240e281c10a962f9a0e2c46f00a20e0428f854f0e9e1cf40ee80f90a96013468a8dc501ea07dc0e28abd07362ada0fbc051066a134c5a141d980a206ec1c0820500a2147c0e88432837708140c3868f0a3e01440fb89e10a9e1d4c39d899104e220246288069086626640dd832f036a1e5c0ec41f78a3e07dc1388ab109a62a7a0fbc205030e1a3c230851f00a207d40fe81bb03f60cbc07d832509a607dc54f41fd88c2147c0fe4205830e02c4230805103db0a0c0f641fd946a024c67a831d022a2d9a0fac51f184a04440fa41fb8a3e299459a809303eb045418e41ed8c26014426480c70192091c0f5c49f1e81061e28f84c9030e290a0f3c61300a213241c1836883bb01440e8c399039b0cbc0e2c3b500a106ee02883990a3e1324283837f065215fc39781c5076906561388372831700a4323418789a6292a0bbc10702af0b2404b413d892e0afa09cc4d3020104c66fe813d1e150426014830681ef0c8405140df80522dca06dc5bb06861f1c0e340d380061b8202ac05501a621cc52140d3837a015601d828f025a1aa41d98fab0da6037c06d80551f6e034c61b40df87663eac36983ad051e09fc0c582cb1f7d015623d805481b7029c4638ea281a718c47dd403b8d5204b407b8fb71f4600ec06f841e80771aa409680f71f6e3e8c01d84170212036c0698faf21fa02fa06dcfa31f6e042430983a508a61f3405f878701b608bc13c410992e618d47dd40f7825a1aa47d18fbb005218cc58b403b825a1aa47d18fb71f7618d44b980bf12ce0e9401d80db045e09e43c087db09a6112206dcfbb146e031c2ca81cc817b004405e40cf8be613dc0838029019e3da42a0803c81ab231c01e9076814300a405040d18052190205ec00310ce1b82022c4c902ae0ab201ec457056100be2ba9140800f3d9409c8f9e80070cec23f80070006099c01785e08007000c19d8403020201641de8029005e13ec1e782a901b9000e19d847f005a10bc0018029008a00f2001c007038e1b5c0014045800e10940bb80450dae100c0c384ef0dd223d2031c9b903a227aa003c1e70ba6001c08480070b6d00f61de80dc800f174c0034025832a25ca003c02909060cec0bd876b06660c4c00382131e2e018c25987f502de1eac1f48551004a162405e83df085e00a448b806b089e00040688c6b0e16185c01e80da81a300a4241851f0922109428440bd80c61eac014848302de42c405e82ac804b0cec28f8029090612443b590b101a20ce406a868b04ba1b941a787790a11001e01484830a3e0cec0bd90b1067204c436c8735098615ac24d80d5104a0e8c00384810f5602b421780f703ba097c000802903760ef401241bb8052113c03582c501ce185c39c873d0375035685880290676035414880f703b9035636c80290906147c06883390a960352098c0290906124419d876b02621094258817b06b6358a0f3c33b08fd076e11c80b683ab0d6c409401b80e201bc00d41d18e0627c20e7c1f50441072e6fa81451bd9072630681ac8067132c26981eb006506ee60b8ba51a8e27aa0d3cc030e122e320cacaad04da2e920c7c41d085a30020b2c4cb1835047626589dc816f0b940a2813f1dd901162a280d68007099c251854503621df424580030dbe01140e38579074d011600186df0a8a06c424586830ace1b7c1de8c1a8007)) (q (ReplayFast.packedGroup 6 0x18602f8029051e114403085d900bb01741f080ec80c300ec02f828f08a202fc149805b001a158c01880990b220cbc13d8aa715ea3c6c2f981e109720d3418280610b2e04ac0c48077016e1ae43698ed0816f00ec02f85630062016c0b281c080ef00ec02f85630062231c454828680cf00ec445403f8742120201ec285051620447c380d0801b00ec01e805f0ac600c40148307038200341478032801b00ec02f803f005212f4228818b001a017602f8029130a019a01fc03b00520c1c02f85930aaa156c2af803f05160a142f8861101a100fe01d855b005212f402f803d007e114201ec03b00be00c4014810b097e080426180b7007a1554350805d05160a142f88b0301a1017601d802900be0804261803d0cae1a842ec84f509e6137c1f084bf021600c4228818b01da20441b3817b0746120440a821108ee017201ec03b00be00a426f807507c2042c10084c3097e158c01886a701ae03b43928035024601dc078803d081e03f446c40d7807600c402f802909be0f8410084c30d4e02dc2ec828f050a05ec30886a501a22b9403340b7807600a402f84df07c2080426180310abe154c05b86a7051e0a140bd81990d49017e01d8541007600a4161805f01ad03c601883091725017e147847f00760a2c02f8541014d017e03a8285051e0a2c1de803101e2064421380f301f20f24433805f0aaa15440c640f98052064a079c3bd005201ac6f2819302e903c601d8540807f144401f40ed805228da022c4870089035e014865881970044291405580220152060c075034d002e018800a817b00a444240b7805220e205ac4991a5502be03a8bf2814b01d45ac408d80ea273a039c499083100662a5801880cf1444868403180761504018405b80760422028c5730bd1013e01480a4809b10f45194031807600a416180bc804f150c1e084050d1a072200ec011003a009c01884d913d900c6013801d00220a4c6de87410e9a00d426c8a4902c23012013c2a7003a085400885f3020e30645f08c1513b60c9428d802700da3db41978b62804f0a9c10a8be113b6004460c8325020e00c4214802700f20a4c2b4403180220a9c138826b009e2a6c3f38ae8804f02540978f5d1cfe01a4197829308e2004a00ec011004e00c428e801d068e013401a85bd00da2a9c5af404d854e19842a481e4803b147440c87470f760ddc008801d006a19840d18bf48063009c00889d90df6275a013c0270cca03fc00882a70be6041c0188f81154e17ba018c031004e2a9c0334031804e00440ff80350b8a2a9c3b440278022009c07981ff006a16f426c8b6e804f145433280ff06ee00442758317052a00d45b585bd09b2279a008c33b0021007e6fe81431df1004601d805100220a4c00f80310132009c2c98d990076164c06382c3047200ec01480c9090e1444026806b05d21094867404d8076311462184430395009e01d8011058600a400f80510062032414980c71fe6120c238812908160fac01a80270472032c0e5809502360d92018c03b003e004414980c7058600a47f980310b2601342d080c908120b1c3838035004e08e40a681310196025408c404d80223fcc0e0803b00220b0c014801f019200c42c98293018e3fcc0288035004e08e40de8f0b016e100406580f5103646a468e403180620044370867d090e01641708526806300447f980d6803f0a4c028803121ce1fd4835803b00a61f9c008805121261b84141898b0c9e07540fc801f10e900c601d80110a22014484986e1050601343278dc1126211e464f8cb68023014407c8011239600c402d839b0506262c0468505035e1fd42a9825280b700ec36f803122761b8407c859314de0bfa018c0310526016c06380af016d016e01d807300b603e401882c700e21b842c9801107360a0c4c5850504b60452057c293047101ce01882930fce031c0ed405b807600c414980f90b26029c27487e703b500c601d86df0dc203e42c98051020e19b40188293059e262c89e8cd103be01e41448071013603b4060803b02520a4c0398593002205040e090a3015e016c01a40af852602d42ef80af095e05f202dc5ef049203c402d877f0b023c220a0c03b0b26004424b8da904720bb4738411b8282398a08cc49d124504568e586e120be21f4176857705c6045207cc05105261b8404580f91fda0b1a07cd15d0c1d01465ff803b01f2164c24884bd00a21cb408c405180760a4c02880f90b260b1c03980d681f300ec08d80f900520c1c00880d682372a9c05340f9954e0a4c02880f900e617bc17682690aed01ce7f9807281f300ec1498051058e03e429f872d060d0456740813f1cf503e60e085ef05da1ccc0a581151cf6051474a405181f2046c2058050823700ec16180510b26046a028c03b0b2205a402882c3079d046e2c8816907a10146014829300a214bc08d817107d6056c20185aa82e303240adc283036a0f7207cc59101f2056c36f830503bd05a62bc86e082b7056c2bd86e082b72a9c0d240f980a2164401d829b06fe2a8411f83cf0b260f42028c591078605e4055404d98da0a0c4c0403b80760364028851f099213b402680f903820e7c4f08c231486453c0e240f980760364026840300a2132426984cb01f20a3c00884511496306c4f785bb077211b45f740f980a200ec06c804d0806134c26584c9148e) (ReplayFast.packedGroup 6 0x2e45bb40cf9716033c5c282d514e502e61b780b8819b2fd40688bdf05aa2a62050c0a1136d032e07480a1019a02b42a5817b01d20db40c3810b006601ac07080cb0a2e070c60d40cd819a03a6085818f0a96061c4db8a7300d60de40498197033a0b32066c54b02f60db455a8187014200cc065c10b00d6063c07481970e7603f43d2819d01722d82034c49900d2113c2ec8c2480d303ac0348c250216152c149853f0b7606744f78ab101260de404380cd013e032c51f40cd97ea032e03580fd032d027e0438379012606542fc813080d314fc02585730b760a4c1c186e50932074404f80690032029c463812d2182035c2d880cd00a602fc243898b019503360f8855f0736097409b83b3019a186c6518ecf054604fc17c8e9e819b326c76582a3027e0be474d40698526088c063818900da01a405388c71ced027e5fc89df148207645f240698a7e174403681890526088c0638ccd00961b9424c8145019a01a40a3801f1e6e0b24317809f020d033614980c7044601b40c480cd00ea0a24797417182e2028404a8bee81430a3405040d586f603520eec5370bfa1ff20edc1151a62068a028c32106361172026c40b0fc1002e005805080530134014401d801600740144195832a00a209ec00b027900960058024822f002c08b408f8016023a06ec00b01b9063e005818f005100ee01d844280f7002c03d41d988da00a20eac00b08a9074e005849683a300ec18341cd80760c320e5c00b05bd07162b08028837f002c1b441bd86ba00a20ddd06f0051040e0818028836f002c12941b586c200a20d7c2f300510246048802880d701ac01441ab80161e220d3c00b1001068e0d18028834b170c01441a1885200a20ccc00b0b09065e30480288323002c385418d87b600a20c5c00b0ed1062600582ca830f00a400584728303002c267417f801606020bec00b080105e6005826882eb153c014409f8076027a011c00b004505c6479802882d72bb40144169939200a20b0cadd0051056e626802882a300ec412414b82d600a20a2c03b032d05060d580288277085c0144133848200a2031c00b00c504c61698028825f1cfc01440e181c200a2096c00b0265011e01d8046825731d401441298eca00a2091c03b1fc5047e67a8028823732d40144119952200a208ac4370051044600583b6821300ec8ac40cb8016032a073c0e70051024e049802881ff09b401440b1816200a207cc00b210d03ce0059084816702cc0144095812a00a2078c00b174903b60058c1681d7002c61b40e981d200a2072c0e50051035e00585ec81ab002c5b940d18016304a067c00b174103260058b40817f00ec28440bd80162aaa05bc00b155902ae00589ea8143002c4f3409980160a42043c271005101e6139802880ef1184014407584d600a2036c00b019101860058bec80bf00ec25e405d8c162eaa02dc219005100f60088b2f13162b9a019c111005100be014800b118900a6005805b005e00f44bc853f0b7600cc4bb802909a6259c02e891d064a017c4b18585032600140c283b3191e2a9c43b405f806613644bb405d801600bc465802912a6016c4b9827b154e08cc03c405b805e00f44bc829311c200cc4bb892b11960d2448e87c905cd00f60058033027625da017c02f126d00ce0178011126d00be0058973007a00cc01785c900b609bc47c405b8052232c019803d005e016c4a9832115e216ec2e480a311f100be017896280b7002c01e80330b920e4c014895312e622ec47282d5122900ce0058032805f0e940bd802f0996259a017c00b007600a401e802f12a625cc02d812712b6232c4bb82d5060e1c6c47c802d07c2159202dc95b001600a44a98513007a0e944b9892b1162232c1c982d5123a23e4036865d0a6d00f6005803c8087002c2da8606806300ec243917b1ae61302017c00b02a100a6005802f00520e94018800d116216242018966805f002c017803b12c60af41de403d874a245a019c3a5116100a601489368063002c017c973121200a600889770452042c210400d8076164a005c05f007a0a14228818b017a16ec002800b008600341d18311005e00ec02f803d050a002c05e80430ac6262c0198100801b00f4005898b02f5002e01d803d050a017c006856300ba002c8ae812d02160282005c03b001a00f402f828500ba1fd402d8563006200a4149831f067a018403a803b00620174149833d063e003401e805f050a1fd422885630052176c0058277115d01d60538277037e0bb47404061807600c402e833d063e017c03a85630a6a033a02ec03d00be0a140c5800d005201740bd816d024e047c2e3824b03de006c206405d807a06d402f828508a20cbc55381e080b700ec02f8563020e00ec006805f0ac6465c01e8285017a062c22884850086016c19583f1005f042c017405b80760034075803d050a017c2b180ab0136068201ec05b007a0704030803b00be158c019c031006500f601d800d00c205ec0b6805b00be158c01880290216176455a812109e201d402e828b007a029c04c86a7016e075c04d801b03a6021c0f985a30c2217cc18f80771d9e111476440b7807600a402f8031001a01840bd816d0bb2042c02d805d007a2ad404c86a70516029c03a856311661a0c15080d48133017c014855107c22614290405d8052017c2ec805d08a1))) (q (q (ReplayFast.packedGroup 6 0x2c0608bd90032016c571400b8002152c002c7a901b1000e35880018006301c00282930006292c000800d000a002c29f85bb000627bc0ec8bee8003100c000400b8016001400180b88017000c60380010a6205d43a9871d0162002c0d78129001f003401a400b800627bc005837d1875002e00189ef000205d43a7873d016214c408a803501d6002c03b8621001a0e540da400b800600144f7800102ea1d3c39e8c3b0b52032c0194005800606040e8800f000a002a007c003014100160018005089e2ea43e48003180e0dbc5a180fb001e152c039801d17dd003e1b780790006301c0198ab1032e0b5403580bb17dd002e00181650001001607580038016000c0088b87000a0e4c588800f011e26e40398375003b16ec0ed400f801e002e00283930016007406c8b2900f200a454a85c101ee274a014c00b000a00042e480e2803b002c0018bd8801700141c980030002002c0308079164627341b5832101f6007405382ed151e19140ac834501de1d1c3b8833320da082200ec5c91135002e00283930006002c014867515e217242dd84dd003a076c03c80010dc20ccc36c8557136100a600580010052047426582d5153900a60028011000201cc2dd811d012a0332005c005072603241b5800100162bc42dd80308017132c076400580160044002800300f5002e0088063000600d4008800500160df40ed85bd01e1002e0088baa800b2e342fd80d880070004006840280030014008800b001a000400181010b120ef45c940038002002c2a58005001a0044080858900060ef40bf4003800a002c00680030002152c00881010b120e4c0bd810700d600a404c841b005a23ec10e8e08805b00342c4808b01a500a600280110202002c006800100060e4c2c4810703a229b4026801680170014000839300220404017800b005200b403c8bd913a62a5459485c101460c541af8b5a805b0364014c005002204040008393005e002c00e80a703a216240bd8107005a09d41768e870c4a186c014402d820e029c2278061034e1be463d80ab004a02dc15a81c515a6037a00ec0c91356299416a8b2280170014008810100020744016856507c21b9424c80730ba205141c98589016a41a443084c521c200bc00e85030a6e19742dd817b06be229c0b781dd02da049400581cf127e01b40388045019200f4057808d0f860292022c07902d6186c7b281431c8100f6064806106d600c60ed80aa805f01a40028011020200040e8802d005e17d40c8808f0aca06e4062402f800a004404780050022040400081d1005a1b9424c80730ba2159405a8145003a140c0bd80050022040400081d1005a15941f083930b1201cc2e8869b098a438429b8127114e05bc15281dd001601b409a40299d163a2407990c0803b0f840234001800a0044014802f003a018c00080350062076c1be8baa8063004402e4001800a0044080800d006200a401e80490c5a0034248800100bd00f6002800d00d6000c0088101005e0074022806d159a06440598065007901260028011020200a4017801d008a01dc006806b0022018c5d581bd011201243a3873b01ce02b42098067047a0ef41e380dc809300446e28d15162203d42cf8296808b00440bd402f8052001400880790e06302403b802f039601241c8815b0162052c0da87530e9a0224006873b0e3a1e7c01a81a5040620dc5598afd090a2d12017c029000a00440808703181201ec381805100220034001806b0e0601e402b80ad01662ad457e80d500ce0e34443805918ae0112014c0050022040403480cf001a000c035876b02f6034403180ad156a03541c6831b005216e406e805918ae13bc20888f50dbd00a6034800500220404067800d092201ac0bd80d1015a2ad406a831b00c6017c12f802f01fe0e8c033810d024a04842b88123005202f40f490a7013a2cdc0db4029829200a405b40d18006004402b83210636032442180d480af00c40358df502da015a067c005002201a406c807b806a018c04a851b025604bc3a34069800a0044078406582da2944032403d80d637f4018c059077a0372014d07501910076002800f80222e32002c00f038200c407580b9000a062c01e8c07187601dc05881bb13dd00160b18005045e031c1cb8169007a0a2400e85bb00d2042c0358029180d01a60e980350266228200ecf2d0c2e01b4797400582c600f406582d9019e0a240898069016200147968f9d21ce2652002c0cf051200140658395007a01dc0588533036a042c01a807b03b2044400e8265134d033e0658163007a2bec3f380cf01f2111a067c2890b760e044c581b3033e0224342811f0aba3012065caa716ed00f612f8087007a062c1c08af516ed00f601e80b9852606fa01ec07504be00f4034cc0515c20e6c4c58b27029e274201ec62100ea18b431b8c69016214cc3a787530e7a1c743e0844b006a139408589ef10320ef401e819300b20006217800080630604007c069020205ec06580a1180e02e43e48193005a009c0758009019e0b545f740098cde19fc24c86e502a6121c05f85b11592173483880d7028a2ad41f08009001e00c42fe81b1060624fa067c073156102e6050817b019602e403985bb180e05c45f780cd83b6068c1b787bf17261d2c2d240b983a6061c46380cd0b4a1d1c39e873b0f42039405680cf156a) (ReplayFast.packedGroup 5 0xbe053821f00e5006e000817b0242049c092816d02de00740048161001e1b9424c801100e2006c017807900ea00e4053807f00fa0e2405f848b14c6081c16b403983562b32017c00102c21b9424c900d096a02fc03f8085007200bc2ea40398dca0e248398224805b000400e800f093200440e686d30016029c49140218da6248a004c00100120074007801103ae06a400585d5014e0614039400b820a0002004c02d003a003c37284990ed6002409e80390c1a177405f4009805a007400780090b36025c0e38389008a06140178920801300f40bd81730ed602b400e802d04be003c372801100120b1c00583870102169a005c0010e12002c0d08b1080130004001817b02e61dac05681d304be1b9424c80f522ee0d441f081cd013200bc12285d501ca0b04010873900121cf41968604807b00f40bd4045804e041a01ec001005a007400784990022019c240809906960734302859b07c2086c1a88105124100ce0d4800e805b00b4000801d00221c2404740318baa0002017c09501262a3a016c00f00e6007400786e50932174410781450002003c1c480110b3605ec3b5816f024e0c3c2fe80298f9200a200ec10b00310046008802501d90046000800301e20dbc00c800d00c2003c00e87c9019203ec09587450f16045c19380d90022076c06d8644803b01cc00e80d8801f000c0c0400580320014007847b00660182002c001000a02c4369802d005e3ccc01880358a22017a018c163000a02c40bd803111fa3bd2018c00f066a069a017c019001a074a016c02d0002058c00280c70da6003c01781d500c213a404a81d91d9216ec0bd83b3075e14fc83e817880331084000400f8002108400c8031001d00660b18019005a05ec018802f000a14fc54785bb013d00660178031000a01dc299854b00322b5c2fb80751f8e06343568d6b0e9e13941a0873d0286057200cc54b0032002a019c02f000a146c04a812f0e8e1d4c0af833f023100c60178005012a076430b862d02760cfc08d402f8156000411d8005016201dc37d89f1005e27342a58991010e00c43a9873b01ce00340354031800208ec00286fb13e200bc4e6854b132220244cc80b10a6631a40b38899136100be0028077016214cc43889990032264437c8087029603941a2833f0e721dbc0a0402d8002003421040298e1213645c94005800a274a005c00109aa0182002c00b000a0002005c0030052002c0ce86028017000411d800b00521b4c025866f0a7e1b9428880a7020604b42e6802d090e02fc0b083b3191d00b6300800080532fdc012c4d9000100460128079010e29da005c001000a036400080730b76)) (q (ReplayFast.packedGroup 4 0x42108017001e041c1ea810b029a000400480070036424400ec6d30121006e0028003000e06640df40178006003c083819307aa42a42d0856b0b3202a400183d5020e46ac562858d004e162c0aa803a802b00140008009001a060c010400f80221f240074009800a002400a8025147d0056288805f08160062008c001000a002400840138306029c2ea401189b228fa007c005000600240df400b80aa0014000830b1485002614980078012001c4dc40098002001c38480aa800f000409c80010842000c0bd8017000e049c19e8001001e00a400840078002002400e800f093200440038015002601d40058921014e00bc0e6887f05ad00560038017001200740078033000600541f0817b02c21b9424c81cd02ae041c19e8045090e15ac01f82f105ea1c9c05f80830a9900562d08176800f00740048161001e1b9424c8011000e00ac0e4860d07c2102405f8043057241c40c980150135001e203817b0b420c6400d807102a20004004801100da001c384819080370004008807900ea01c40a884d9158d005e0bd801d0012058400786e5003600b403780710062005c20381ad098a0c640a88023071244bc17d8003033618ba018c1a908120722016c01b0012078c163802d006e0f840e4401b8012007400780110036078c017800b0061) (q (ReplayFast.packedGroup 3 0x2c2a185790006000421890b308e21682001c003001600440038293001e1fd406390e720d615ac0298041071d000600480070002000c008800b090e003400a84a3001e005c002804f021210140614005800a000c003839b00220054149842300260ecc12b8259037e06e40874017800a001c149800d001201b40be8239003d000600e8000802b00140038293004a00d451f400b801e001c149800a801f003c5538006801f00442888007001e0ecc02f8013800e0a4c0028001084211ec009400f800e0cbc0018005000e0e6421580b8801b001c1498007002e002c007801707860064006814d000e0cbc5538014802f) (ReplayFast.packedGroup 0 0x7001a003c14980150022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30707 : (runProg 6 (evenMask 217) (s30707,get4 s30707 0) p30707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h44 h63 h64 h72 h76 h78 h80 h84 h98 h103 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,Z7597,(R u1 Z3 1)⟩,⟨Z1111,Z5226,Z1111,Z1111⟩,⟨Z1837,(R Z5832 u103 103),Z1837,Z1837⟩,⟨(R Z2812 u63 63),Z6746,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4526,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1231,(R (R Z5472 u63 63) u127 127),Z1231,Z1231⟩,⟨Z2073,Z6040,Z2073,Z2073⟩,⟨Z2991,Z6906,Z2991,Z2991⟩⟩,⟨⟨Z478,(R Z4817 u72 72),Z478,Z478⟩,⟨Z1404,Z5593,Z1404,Z1404⟩,⟨(R u109 Z2323 109),Z6242,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3278 64),Z7057,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5064 u78 78),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2576 49),(R Z6512 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3547,Z7284,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4022 u72 72),(R Z7675 u116 116),(R u1 Z37 1)⟩,⟨Z1141,Z5270,Z1141,Z1141⟩,⟨(R Z1949 u34 34),(R (R Z5856 u63 63) u127 127),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u64 Z2849 64),Z6774,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4670 u63 63) u127 127),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1293 93),Z5499,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2181,Z6084,Z2181,Z2181⟩,⟨Z3041,Z6929,Z3041,Z3041⟩⟩,⟨⟨Z551,(R Z4839 u72 72),Z551,Z551⟩,⟨(R u12 Z1425 12),Z5620,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2357 109),Z6286,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,Z7093,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z923 84),(R Z5120 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1591 93),Z5747,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2649,Z6594,Z2649,Z2649⟩,⟨Z3615,Z7340,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4182 u78 78),Z7789,(R u1 Z90 1)⟩,⟨Z1169,Z5300,Z1169,Z1169⟩,⟨Z1983,Z5956,Z1983,Z1983⟩,⟨(R (R Z2887 u116 116) u128 128),Z6825,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4760 u72 72) u78 78) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1343,Z5528,Z1343,Z1343⟩,⟨(R Z2237 u108 108),Z6134,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3061,(R Z6976 u116 116),Z3061,Z3061⟩⟩,⟨⟨(R u12 Z579 12),(R Z4863 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1470 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2476 80),Z6402,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3451,Z7148,Z3451,Z3451⟩⟩,⟨⟨Z980,(R Z5158 u78 78),Z980,Z980⟩,⟨(R u98 Z1753 98),(R (R Z5773 u63 63) u127 127),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2750,Z6674,Z2750,Z2750⟩,⟨Z3680,Z7489,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4358,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1203,Z5440,Z1203,Z1203⟩,⟨Z2040,(R Z6006 u116 116),Z2040,Z2040⟩,⟨Z2959,Z6876,Z2959,Z2959⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4783 u63 63) u72 72) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1375,(R Z5563 u103 103),Z1375,Z1375⟩,⟨(R u44 Z2263 44),Z6186,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R (R (R Z3104 u108 108) u116 116) u128 128),Z7014,(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R (R Z3104 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z696,(R Z4887 u72 72),Z696,Z696⟩,⟨(R u93 Z1496 93),Z5690,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),Z6460,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,Z7230,Z3498,Z3498⟩⟩,⟨⟨(R (R u84 Z1040 84) u116 116),(R (R (R Z5182 u63 63) u78 78) u127 127),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1799,Z5800,Z1799,Z1799⟩,⟨Z2777,Z6720,Z2777,Z2777⟩,⟨Z3800,Z7518,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3890,Z7634,(R u65 Z20 65)⟩,⟨Z1119,Z5232,Z1119,Z1119⟩,⟨Z1851,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1851,Z1851⟩,⟨(R Z2835 u127 127),Z6753,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z247,Z4546,Z247,Z247⟩,⟨(R u84 Z1238 84),Z5476,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2115 109),Z6054,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2996,Z6912,Z2996,Z2996⟩⟩,⟨⟨(R Z509 u76 76),(R Z4821 u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1408,Z5602,Z1408,Z1408⟩,⟨(R u109 Z2328 109),Z6250,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3282 64),Z7063,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5096 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5726 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2587 49),Z6524,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3564,Z7308,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4042 u72 72),(R Z7706 u116 116),(R u65 Z62 65)⟩,⟨Z1145,(R (R Z5276 u63 63) u127 127),Z1145,Z1145⟩,⟨Z1954,Z5863,Z1954,Z1954⟩,⟨Z2853,Z6798,Z2853,Z2853⟩⟩,⟨⟨(R Z298 u78 78),Z4710,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1315,Z5503,Z1315,Z1315⟩,⟨(R u44 Z2197 44),Z6092,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3048 u127 127),Z6948,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4847 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1440,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2363 109),Z6356,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3359,Z7110,Z3359,Z3359⟩⟩,⟨⟨Z953,(R Z5125 u78 78),Z953,Z953⟩,⟨(R Z1627 u16 16),(R (R Z5751 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2653 u20 20),Z6610,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3620,(R Z7347 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4206,Z7808,(R u1 Z100 1)⟩,⟨Z1181,Z5310,Z1181,Z1181⟩,⟨Z1999,Z5968,Z1999,Z1999⟩,⟨(R (R Z2892 u116 116) u128 128),Z6835,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4766 u72 72) u78 78),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1349,Z5536,Z1349,Z1349⟩,⟨Z2241,(R Z6148 u116 116),Z2241,Z2241⟩,⟨(R u44 Z3066 44),Z6984,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4868 u72 72) u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1483 29),Z5660,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2492 49),Z6416,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3456,Z7165,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z1018 84),(R Z5162 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5778 u63 63) u127 127),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2760,Z6681,Z2760,Z2760⟩,⟨Z3691,(R Z7495 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,Z4426,Z141,Z141⟩,⟨Z1210,Z5449,Z1210,Z1210⟩,⟨Z2045,Z6014,Z2045,Z2045⟩,⟨Z2973,Z6888,Z2973,Z2973⟩⟩,⟨⟨(R Z379 u16 16),(R Z4803 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1384,Z5570,Z1384,Z1384⟩,⟨(R u45 Z2303 45),Z6192,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7028,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4894 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,Z5698,Z1500,Z1500⟩,⟨(R u49 Z2523 49),(R Z6472 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3505,Z7240,Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5188 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5807,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2781,Z6726,Z2781,Z2781⟩,⟨Z3830,(R Z7533 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3991 u72 72),Z7652,(R u65 Z25 65)⟩,⟨Z1128,Z5245,Z1128,Z1128⟩,⟨(R u109 Z1905 109),(R (R Z5846 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6759,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z258,(R (R Z4586 u63 63) u127 127),Z258,Z258⟩,⟨(R Z1251 u72 72),(R Z5482 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2133 u97 97),Z6060,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3009,Z6919,Z3009,Z3009⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1412,(R (R Z5607 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u45 Z2333 45),Z6262,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7083,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩,⟨⟨Z883,(R (R (R Z5101 u63 63) u78 78) u127 127),Z883,Z883⟩,⟨(R u29 Z1556 29),Z5736,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),(R Z6578 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3575,(R Z7314 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4138 u78 78),(R Z7721 u116 116),(R u65 Z66 65)⟩,⟨Z1149,(R Z5285 u103 103),Z1149,Z1149⟩,⟨(R u98 Z1963 98),(R (R Z5867 u63 63) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u64 Z2857 64),Z6807,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z309,(R (R Z4726 u63 63) u127 127),Z309,Z309⟩,⟨Z1323,(R (R Z5507 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2229,Z6106,Z2229,Z2229⟩,⟨Z3052,Z6954,Z3052,Z3052⟩⟩,⟨⟨(R Z563 u76 76),(R Z4855 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1446,Z5636,Z1446,Z1446⟩,⟨(R u45 Z2395 45),Z6368,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3384,Z7119,Z3384,Z3384⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5137 u63 63) u78 78) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1646 80),(R (R Z5760 u63 63) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2713 113),Z6624,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3647,(R Z7371 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4250 u63 63) u127 127),(R Z7835 u116 116),(R u1 Z104 1)⟩,⟨Z1193,Z5421,Z1193,Z1193⟩,⟨Z2031,Z5982,Z2031,Z2031⟩,⟨(R u113 Z2927 113),Z6851,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,(R Z4772 u72 72),Z357,Z357⟩,⟨Z1354,(R (R Z5550 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6158,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u64 Z3070 64),Z6989,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4874 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R Z6428 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,Z7202,Z3463,Z3463⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z5169 u78 78) u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5787 u63 63) u127 127),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2769,Z6692,Z2769,Z2769⟩,⟨Z3756,(R Z7506 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4462,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1217,Z5460,Z1217,Z1217⟩,⟨Z2050,Z6022,Z2050,Z2050⟩,⟨Z2979,Z6893,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),(R Z4808 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z5578,Z1393,Z1393⟩,⟨(R u109 Z2315 109),(R Z6210 u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3205 u128 128),Z7041,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4899 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1504 29),Z5703,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2531 49),Z6480,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3531,(R Z7259 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5192 u63 63) u78 78) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1823 44),(R (R Z5816 u63 63) u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2785,Z6734,Z2785,Z2785⟩,⟨Z3857,(R Z7540 u116 116),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4009 u72 72),Z7662,(R u65 Z31 65)⟩,⟨Z1135,(R (R Z5257 u63 63) u127 127),Z1135,Z1135⟩,⟨Z1940,Z5850,Z1940,Z1940⟩,⟨Z2844,Z6767,Z2844,Z2844⟩⟩,⟨⟨Z267,(R (R Z4618 u63 63) u127 127),Z267,Z267⟩,⟨(R u29 Z1267 29),Z5491,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u98 Z2171 98),Z6072,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3029,Z6924,Z3029,Z3029⟩⟩,⟨⟨Z524,(R Z4835 u72 72),Z524,Z524⟩,⟨Z1417,Z5612,Z1417,Z1417⟩,⟨(R u45 Z2337 45),Z6274,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,(R Z7089 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z908,(R (R (R Z5114 u63 63) u78 78) u127 127),Z908,Z908⟩,⟨(R u93 Z1580 93),Z5743,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2615 113),Z6586,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3594,Z7334,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4158 u78 78) u103 103),Z7773,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1158,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1158,Z1158⟩,⟨(R u98 Z1968 98),(R (R Z5871 u63 63) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2869,Z6818,Z2869,Z2869⟩⟩,⟨⟨Z322,(R (R Z4754 u72 72) u78 78),Z322,Z322⟩,⟨Z1333,Z5521,Z1333,Z1333⟩,⟨Z2233,Z6120,Z2233,Z2233⟩,⟨Z3056,Z6966,Z3056,Z3056⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4859 u72 72),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u84 Z1454 84),Z5644,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2421 109),Z6382,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3393,Z7137,Z3393,Z3393⟩⟩,⟨⟨(R u84 Z969 84),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u98 Z1749 98),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2731,(R Z6660 u116 116),Z2731,Z2731⟩,⟨Z3672,(R Z7383 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4334,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1198,(R (R Z5430 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2036,Z5994,Z2036,Z2036⟩,⟨(R u113 Z2939 113),Z6861,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z365,(R Z4777 u72 72),Z365,Z365⟩,⟨Z1360,(R Z5559 u103 103),Z1360,Z1360⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6178,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z7004,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4880 u72 72) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5683 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z6436,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R Z7209 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u84 Z1036 84),(R Z5175 u78 78),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1786,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1786,Z1786⟩,⟨Z2773,Z6714,Z2773,Z2773⟩,⟨Z3794,Z7513,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z218,Z4502,Z218,Z218⟩,⟨(R Z1226 u20 20),Z5464,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2056,Z6034,Z2056,Z2056⟩,⟨Z2986,Z6898,Z2986,Z2986⟩⟩,⟨⟨Z466,(R (R (R Z4812 u63 63) u72 72) u127 127),Z466,Z466⟩,⟨Z1400,Z5584,Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z6220,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z7049,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1508 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6488,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3540,(R Z7278 u116 116),Z3540,Z3540⟩⟩,⟨⟨Z1096,Z5218,Z1096,Z1096⟩,⟨(R u44 Z1827 44),(R Z5825 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2803,Z6740,Z2803,Z2803⟩,⟨Z3875,Z7544,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,Z7610,(R u1 Z4 1)⟩,⟨Z1112,Z5228,Z1112,Z1112⟩,⟨(R u44 Z1838 44),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2817,Z6748,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z233 65),Z4530,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1232 84),(R Z5473 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6046,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2993,Z6908,Z2993,Z2993⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4818 u72 72) u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1405,Z5595,Z1405,Z1405⟩,⟨(R u109 Z2324 109),Z6244,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3279 64),Z7059,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1530 93),Z5719,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2577 49),Z6514,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3548,Z7285,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4026 u72 72),(R Z7676 u116 116),(R u1 Z38 1)⟩,⟨Z1142,Z5271,Z1142,Z1142⟩,⟨(R Z1950 u34 34),(R (R Z5859 u63 63) u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2850,Z6775,Z2850,Z2850⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4686,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1299 93),Z5500,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u98 Z2182 98),Z6086,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3045,Z6930,Z3045,Z3045⟩⟩,⟨⟨Z555,(R Z4840 u72 72),Z555,Z555⟩,⟨Z1426,(R (R Z5624 u63 63) u127 127),Z1426,Z1426⟩,⟨(R u109 Z2358 109),Z6288,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3352,Z7098,Z3352,Z3352⟩⟩,⟨⟨Z927,(R Z5121 u78 78),Z927,Z927⟩,⟨(R u93 Z1593 93),Z5748,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2650 u20 20),Z6596,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3616,Z7341,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4186 u63 63) u78 78) u127 127),(R Z7803 u116 116),(R u1 Z91 1)⟩,⟨Z1172,(R (R Z5302 u63 63) u127 127),Z1172,Z1172⟩,⟨Z1984,Z5958,Z1984,Z1984⟩,⟨(R (R Z2888 u116 116) u128 128),Z6830,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4761 u72 72) u78 78),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1345,(R (R Z5531 u63 63) u127 127),Z1345,Z1345⟩,⟨(R Z2238 u108 108),Z6136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3062 44),Z6977,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4865 u72 72),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1473 29),(R (R Z5651 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6404,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3452,Z7149,Z3452,Z3452⟩⟩,⟨⟨Z988,(R Z5159 u78 78),Z988,Z988⟩,⟨(R u98 Z1754 98),Z5774,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2752,Z6676,Z2752,Z2752⟩,⟨Z3682,Z7490,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4366 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1204,Z5441,Z1204,Z1204⟩,⟨Z2042,(R Z6008 u116 116),Z2042,Z2042⟩,⟨Z2962,Z6884,Z2962,Z2962⟩⟩,⟨⟨(R Z375 u16 16),(R Z4799 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1380,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z6188,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7022 u116 116),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z724,(R (R (R Z4888 u63 63) u72 72) u127 127),Z724,Z724⟩,⟨(R u93 Z1497 93),Z5691,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),Z6462,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R Z7232 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R (R u84 Z1041 84) u116 116),(R Z5185 u78 78),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1800,(R (R Z5801 u63 63) u127 127),Z1800,Z1800⟩,⟨Z2778,Z6722,Z2778,Z2778⟩,⟨Z3813,Z7519,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,Z7635,(R u65 Z21 65)⟩,⟨Z1120,(R (R Z5234 u63 63) u127 127),Z1120,Z1120⟩,⟨(R u98 Z1857 98),(R (R Z5842 u63 63) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2836 u103 103),Z6755,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z250,(R (R Z4550 u63 63) u127 127),Z250,Z250⟩,⟨(R u84 Z1240 84),Z5478,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2121 109),Z6055,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,Z6913,Z2997,Z2997⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4822 u72 72),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1409,Z5603,Z1409,Z1409⟩,⟨Z2329,Z6252,Z2329,Z2329⟩,⟨(R u64 Z3283 64),Z7064,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5097 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R Z5729 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2588 49),Z6528,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3566,Z7309,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4046 u63 63) u72 72) u127 127),Z7707,(R u65 Z63 65)⟩,⟨Z1146,Z5281,Z1146,Z1146⟩,⟨(R u98 Z1956 98),Z5864,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u64 Z2854 64),(R Z6800 u116 116),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4714,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1316,Z5504,Z1316,Z1316⟩,⟨(R u44 Z2198 44),Z6094,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3049,Z6950,Z3049,Z3049⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4848 u63 63) u72 72) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u84 Z1441 84),Z5632,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2382,Z6358,Z2382,Z2382⟩,⟨Z3361,(R Z7112 u116 116),Z3361,Z3361⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5126 u63 63) u78 78) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1638 80),(R (R Z5752 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2654 u20 20),Z6612,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3642,Z7351,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4214,Z7810,(R u1 Z101 1)⟩,⟨Z1184,(R (R Z5311 u63 63) u127 127),Z1184,Z1184⟩,⟨Z2001,Z5974,Z2001,Z2001⟩,⟨Z2893,Z6836,Z2893,Z2893⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z4767 u63 63) u72 72) u78 78) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1350,Z5538,Z1350,Z1350⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6150,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3067,(R Z6986 u116 116),Z3067,Z3067⟩⟩,⟨⟨Z618,(R Z4871 u72 72),Z618,Z618⟩,⟨(R u93 Z1484 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2495 49),Z6418,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3458,Z7176,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z1020 84),(R Z5163 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5780,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2762,Z6682,Z2762,Z2762⟩,⟨Z3694,Z7501,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4449,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1211,(R (R Z5453 u63 63) u127 127),Z1211,Z1211⟩,⟨Z2046,Z6016,Z2046,Z2046⟩,⟨Z2975,Z6889,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z434 65),(R Z4804 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,(R (R Z5571 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u45 Z2309 45),Z6198,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3158,Z7029,Z3158,Z3158⟩⟩,⟨⟨(R Z748 u16 16),(R Z4895 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z5699,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),Z6474,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,Z7244,Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5189 u63 63) u78 78) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1815 u97 97),(R (R Z5810 u63 63) u127 127),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2782,Z6729,Z2782,Z2782⟩,⟨Z3847,Z7534,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3994 u72 72),(R Z7654 u116 116),(R u65 Z26 65)⟩,⟨Z1131,(R (R Z5246 u63 63) u127 127),Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z5847,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2840,Z6760,Z2840,Z2840⟩⟩,⟨⟨Z261,(R Z4590 u103 103),Z261,Z261⟩,⟨Z1254,(R Z5483 u103 103),Z1254,Z1254⟩,⟨Z2136,Z6066,Z2136,Z2136⟩,⟨(R Z3021 u63 63),Z6920,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4826 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1413,Z5608,Z1413,Z1413⟩,⟨(R u45 Z2334 45),Z6264,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,Z7084,Z3317,Z3317⟩⟩,⟨⟨(R Z905 u20 20),(R Z5109 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),(R Z6580 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3578,Z7321,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4142 u78 78),Z7725,(R u65 Z67 65)⟩,⟨Z1151,(R Z5286 u103 103),Z1151,Z1151⟩,⟨Z1965,(R (R Z5868 u63 63) u127 127),Z1965,Z1965⟩,⟨(R u64 Z2858 64),Z6809,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z310,(R (R Z4730 u63 63) u127 127),Z310,Z310⟩,⟨Z1327,(R (R Z5508 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2230,Z6108,Z2230,Z2230⟩,⟨(R u64 Z3053 64),Z6959,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z564,(R Z4856 u72 72),Z564,Z564⟩,⟨(R u84 Z1448 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2397 45),Z6370,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3385,Z7120,Z3385,Z3385⟩⟩,⟨⟨Z962,(R Z5141 u78 78),Z962,Z962⟩,⟨(R u80 Z1649 80),(R Z5762 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2714 113),(R Z6654 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3649,Z7372,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4314,(R Z7840 u116 116),(R u65 Z115 65)⟩,⟨Z1195,Z5425,Z1195,Z1195⟩,⟨Z2032,Z5984,Z2032,Z2032⟩,⟨(R u113 Z2928 113),Z6854,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z359,(R Z4774 u72 72),Z359,Z359⟩,⟨Z1355,Z5554,Z1355,Z1355⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6162,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6990,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z5675,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z6430,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,Z7203,Z3464,Z3464⟩⟩,⟨⟨(R u84 Z1027 84),(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1765,(R (R Z5788 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2770,Z6696,Z2770,Z2770⟩,⟨Z3763,Z7508,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4466 u63 63) u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1221,Z5461,Z1221,Z1221⟩,⟨Z2053,Z6024,Z2053,Z2053⟩,⟨Z2983,(R Z6895 u116 116),Z2983,Z2983⟩⟩,⟨⟨Z455,(R Z4809 u72 72),Z455,Z455⟩,⟨Z1394,Z5579,Z1394,Z1394⟩,⟨(R u109 Z2316 109),(R Z6212 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3206 u128 128),Z7042,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4900 u63 63) u72 72) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),(R (R Z5704 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2553 113),Z6482,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3533,(R Z7266 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u93 Z1088 93),Z5210,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1824,(R Z5819 u103 103),Z1824,Z1824⟩,⟨Z2786,Z6736,Z2786,Z2786⟩,⟨Z3861,Z7541,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4010 u72 72),Z7663,(R (R u65 Z34 65) u97 97)⟩,⟨Z1137,(R (R Z5267 u63 63) u127 127),Z1137,Z1137⟩,⟨(R Z1946 u34 34),(R (R Z5851 u63 63) u127 127),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u64 Z2845 64),Z6768,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z268,(R Z4626 u103 103),Z268,Z268⟩,⟨(R u93 Z1281 93),Z5492,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2172,(R Z6078 u116 116),Z2172,Z2172⟩,⟨Z3033,(R Z6926 u116 116),Z3033,Z3033⟩⟩,⟨⟨Z528,(R Z4836 u72 72),Z528,Z528⟩,⟨(R u12 Z1419 12),Z5615,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2338 45),Z6276,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3327,Z7090,Z3327,Z3327⟩⟩,⟨⟨(R u84 Z920 84),(R Z5116 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1581 93),Z5744,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),Z6588,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3595,Z7335,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4162 u78 78),Z7774,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1160,Z5295,Z1160,Z1160⟩,⟨(R u98 Z1969 98),(R (R Z5872 u63 63) u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2870,Z6820,Z2870,Z2870⟩⟩,⟨⟨Z323,(R (R Z4755 u72 72) u78 78),Z323,Z323⟩,⟨Z1336,Z5522,Z1336,Z1336⟩,⟨Z2234,Z6122,Z2234,Z2234⟩,⟨(R u64 Z3057 64),Z6971,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4860 u72 72) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u84 Z1457 84),Z5645,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2435,Z6384,Z2435,Z2435⟩,⟨Z3395,(R Z7139 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u84 Z970 84),(R Z5150 u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u98 Z1750 98),Z5769,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2734,(R Z6662 u116 116),Z2734,Z2734⟩,⟨Z3675,(R Z7386 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4338 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1199,Z5433,Z1199,Z1199⟩,⟨Z2037,Z5996,Z2037,Z2037⟩,⟨Z2942,(R Z6869 u116 116),Z2942,Z2942⟩⟩,⟨⟨Z366,(R Z4778 u72 72),Z366,Z366⟩,⟨Z1368,(R Z5560 u103 103),Z1368,Z1368⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6180,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7006,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z6444,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,Z7216,Z3491,Z3491⟩⟩,⟨⟨(R (R u84 Z1037 84) u116 116),(R Z5176 u78 78),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1788,Z5797,Z1788,Z1788⟩,⟨Z2774,Z6715,Z2774,Z2774⟩,⟨Z3795,Z7514,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4506,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1227 u20 20),(R Z5465 u103 103),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2067,Z6035,Z2067,Z2067⟩,⟨Z2987,Z6901,Z2987,Z2987⟩⟩,⟨⟨(R u12 Z471 12),(R Z4814 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1401,(R (R Z5585 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u109 Z2320 109),Z6224,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3275 64),Z7054,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z5058 u78 78),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1509 29),(R Z5709 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),Z6498,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3542,(R Z7279 u116 116),Z3542,Z3542⟩⟩,⟨⟨Z1101,Z5220,Z1101,Z1101⟩,⟨Z1828,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1828,Z1828⟩,⟨(R Z2809 u63 63),(R Z6742 u116 116),(R Z2809 u63 63),(R Z2809 u63 63)⟩,⟨Z3876,(R Z7553 u116 116),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3887,(R Z7618 u116 116),(R u1 Z18 1)⟩,⟨Z1114,Z5229,Z1114,Z1114⟩,⟨(R u98 Z1845 98),(R Z5835 u103 103),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2820,Z6750,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z239 65),Z4538,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1234 84),Z5474,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6048,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2994,Z6909,Z2994,Z2994⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4819 u72 72),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1406,(R (R Z5597 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z6246,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3280 64),Z7060,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5092 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z5722,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2578 49),Z6516,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3550,Z7290,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4030 u72 72),Z7680,(R u1 Z41 1)⟩,⟨Z1143,Z5272,Z1143,Z1143⟩,⟨(R u98 Z1951 98),(R (R Z5861 u63 63) u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u64 Z2851 64),Z6777,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4690 u63 63) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1304,Z5501,Z1304,Z1304⟩,⟨(R Z2185 u108 108),Z6088,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3046 u127 127),Z6946,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z556,(R Z4842 u72 72),Z556,Z556⟩,⟨(R u12 Z1429 12),(R Z5627 u103 103),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2360 109),Z6350,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3353,Z7107,Z3353,Z3353⟩⟩,⟨⟨Z934,(R Z5122 u78 78),Z934,Z934⟩,⟨Z1606,(R (R Z5749 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2651 u20 20),(R Z6606 u116 116),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3617,Z7344,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4194,(R Z7804 u116 116),(R u1 Z92 1)⟩,⟨Z1177,Z5308,Z1177,Z1177⟩,⟨Z1987,Z5960,Z1987,Z1987⟩,⟨(R Z2889 u116 116),Z6831,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4763 u72 72) u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1347,Z5532,Z1347,Z1347⟩,⟨(R Z2239 u108 108),Z6138,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3063 64),Z6980,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4866 u72 72),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1474 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),Z6408,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3454,Z7150,Z3454,Z3454⟩⟩,⟨⟨(R u84 Z1016 84),(R Z5160 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u98 Z1755 98),Z5776,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2754,Z6678,Z2754,Z2754⟩,⟨Z3684,Z7492,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4418 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1205,(R (R Z5442 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2043,Z6010,Z2043,Z2043⟩,⟨Z2965,Z6885,Z2965,Z2965⟩⟩,⟨⟨(R Z377 u16 16),(R Z4800 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1381,Z5567,Z1381,Z1381⟩,⟨(R u45 Z2299 45),Z6190,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7024 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4891 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1498 93),Z5695,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6464,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3501,Z7234,Z3501,Z3501⟩⟩,⟨⟨Z1042,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1042,Z1042⟩,⟨(R (R Z1812 u97 97) u103 103),Z5804,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2779,Z6723,Z2779,Z2779⟩,⟨Z3818,Z7520,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3978 u72 72) u78 78),(R Z7637 u116 116),(R u65 Z22 65)⟩,⟨Z1124,Z5240,Z1124,Z1124⟩,⟨(R (R Z1869 u108 108) u116 116),Z5843,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6756,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z255,(R Z4558 u103 103),Z255,Z255⟩,⟨Z1242,Z5479,Z1242,Z1242⟩,⟨(R u109 Z2122 109),Z6056,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2998,Z6915,Z2998,Z2998⟩⟩,⟨⟨Z512,(R Z4823 u72 72),Z512,Z512⟩,⟨Z1410,Z5605,Z1410,Z1410⟩,⟨(R u45 Z2331 45),Z6258,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3284 64),Z7066,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5098 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2589 49),Z6570,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3572,Z7311,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4122 u78 78),(R Z7718 u116 116),(R u65 Z64 65)⟩,⟨Z1147,Z5283,Z1147,Z1147⟩,⟨(R u98 Z1957 98),(R (R Z5865 u63 63) u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u64 Z2855 64),Z6801,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z300,(R (R Z4718 u63 63) u127 127),Z300,Z300⟩,⟨Z1321,(R (R Z5505 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u44 Z2199 44),Z6096,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3050 u127 127),Z6951,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4852 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1443,Z5633,Z1443,Z1443⟩,⟨(R u45 Z2386 45),Z6360,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3375,Z7113,Z3375,Z3375⟩⟩,⟨⟨(R Z958 u20 20),(R Z5133 u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u80 Z1640 80),(R Z5753 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2682 49),Z6616,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3644,Z7362,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4222 u103 103),(R Z7833 u116 116),(R u1 Z102 1)⟩,⟨Z1186,(R (R Z5312 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2002,Z5978,Z2002,Z2002⟩,⟨(R u49 Z2895 49),Z6848,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,(R Z4769 u72 72),Z354,Z354⟩,⟨Z1352,(R (R Z5541 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u44 Z2247 44),Z6154,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3068 44),Z6987,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4872 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5664 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),Z6420,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3460,Z7177,Z3460,Z3460⟩⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z5164 u63 63) u78 78) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5782 u63 63) u127 127),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2763,Z6683,Z2763,Z2763⟩,⟨Z3696,Z7503,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4451,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1215,Z5454,Z1215,Z1215⟩,⟨Z2048,Z6018,Z2048,Z2048⟩,⟨Z2976,Z6890,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4805 u72 72) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R (R Z5576 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u109 Z2313 109),Z6200,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3169 64),Z7037,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1502 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),Z6476,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3527,Z7245,Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5190 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5813 u63 63) u127 127),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2783,Z6731,Z2783,Z2783⟩,⟨Z3854,Z7535,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4002 u72 72),Z7658,(R u65 Z28 65)⟩,⟨Z1133,(R Z5250 u103 103),Z1133,Z1133⟩,⟨(R (R Z1920 u97 97) u103 103),Z5848,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2841,Z6762,Z2841,Z2841⟩⟩,⟨⟨Z262,Z4594,Z262,Z262⟩,⟨(R u29 Z1255 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2152 44),Z6068,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3023,Z6921,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4830 u72 72) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1414,(R Z5609 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2335 45),(R Z6270 u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3319,Z7086,Z3319,Z3319⟩⟩,⟨⟨(R Z906 u20 20),(R Z5110 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1565 29),Z5740,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2613 113),Z6582,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,Z7323,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4146 u78 78),Z7730,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1154,(R Z5288 u103 103),Z1154,Z1154⟩,⟨Z1966,Z5869,Z1966,Z1966⟩,⟨Z2859,Z6813,Z2859,Z2859⟩⟩,⟨⟨Z320,(R (R Z4751 u72 72) u78 78),Z320,Z320⟩,⟨Z1328,Z5516,Z1328,Z1328⟩,⟨Z2231,Z6114,Z2231,Z2231⟩,⟨Z3054,Z6962,Z3054,Z3054⟩⟩,⟨⟨(R u12 Z567 12),(R Z4857 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u84 Z1450 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2409 109),Z6372,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3390,(R Z7122 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u84 Z967 84),(R Z5142 u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1654 u128 128),(R Z5763 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2719 113),(R Z6656 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3651,Z7374,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4326,Z7844,(R u65 Z116 65)⟩,⟨Z1196,Z5426,Z1196,Z1196⟩,⟨Z2033,Z5986,Z2033,Z2033⟩,⟨(R u113 Z2933 113),(R Z6857 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z360,(R Z4775 u72 72),Z360,Z360⟩,⟨Z1356,Z5556,Z1356,Z1356⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6164,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u44 Z3072 44),Z7001,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4877 u72 72) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z6432,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,Z7206,Z3465,Z3465⟩⟩,⟨⟨(R u84 Z1029 84),(R Z5173 u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1770,(R Z5791 u103 103),Z1770,Z1770⟩,⟨Z2771,Z6704,Z2771,Z2771⟩,⟨Z3773,Z7509,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z194,Z4470,Z194,Z194⟩,⟨(R Z1223 u20 20),Z5462,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2054,Z6030,Z2054,Z2054⟩,⟨Z2984,Z6896,Z2984,Z2984⟩⟩,⟨⟨Z459,(R Z4810 u72 72),Z459,Z459⟩,⟨Z1395,(R (R Z5580 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u109 Z2317 109),Z6214,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3207 u128 128),Z7045,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4901 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1506 29),Z5705,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6484,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3536,Z7267,Z3536,Z3536⟩⟩,⟨⟨Z1091,Z5213,Z1091,Z1091⟩,⟨Z1825,(R Z5820 u103 103),Z1825,Z1825⟩,⟨Z2787,Z6737,Z2787,Z2787⟩,⟨Z3866,Z7542,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4011 u72 72),Z7665,Z35⟩,⟨Z1139,Z5268,Z1139,Z1139⟩,⟨(R Z1947 u34 34),(R (R Z5852 u63 63) u127 127),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2846,Z6770,Z2846,Z2846⟩⟩,⟨⟨Z283,(R Z4642 u103 103),Z283,Z283⟩,⟨(R u93 Z1286 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u98 Z2179 98),(R Z6080 u116 116),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3034,Z6927,Z3034,Z3034⟩⟩,⟨⟨Z531,(R (R (R Z4837 u63 63) u72 72) u127 127),Z531,Z531⟩,⟨Z1420,(R (R Z5616 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u45 Z2339 45),Z6278,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3335,Z7091,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z921 84),(R Z5117 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1582 93),Z5745,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2617 113),Z6590,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,Z7338,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,(R Z4166 u78 78),(R Z7782 u116 116),Z88⟩,⟨Z1165,Z5296,Z1165,Z1165⟩,⟨Z1974,Z5935,Z1974,Z1974⟩,⟨Z2876,Z6821,Z2876,Z2876⟩⟩,⟨⟨Z340,(R (R Z4756 u72 72) u78 78),Z340,Z340⟩,⟨Z1337,Z5526,Z1337,Z1337⟩,⟨Z2235,Z6124,Z2235,Z2235⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6973,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4861 u72 72),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R Z1462 u76 76),(R (R Z5646 u63 63) u127 127),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6386,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3397,Z7143,Z3397,Z3397⟩⟩,⟨⟨(R u84 Z971 84),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u98 Z1751 98),Z5771,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2748,(R Z6666 u116 116),Z2748,Z2748⟩,⟨Z3677,Z7390,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4342,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,Z5436,Z1200,Z1200⟩,⟨Z2038,Z5998,Z2038,Z2038⟩,⟨Z2946,(R Z6872 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z369,(R Z4781 u72 72),Z369,Z369⟩,⟨Z1369,(R Z5561 u103 103),Z1369,Z1369⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6182,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7007,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4885 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z5688,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),Z6452,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3493,Z7227,Z3493,Z3493⟩⟩,⟨⟨(R (R u84 Z1038 84) u116 116),(R (R (R Z5177 u63 63) u78 78) u127 127),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1789,Z5798,Z1789,Z1789⟩,⟨Z2775,Z6718,Z2775,Z2775⟩,⟨Z3797,(R Z7516 u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4510 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1228 84),Z5466,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2068,Z6036,Z2068,Z2068⟩,⟨Z2988,Z6903,Z2988,Z2988⟩⟩,⟨⟨(R u12 Z472 12),(R Z4815 u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1402,(R (R Z5586 u63 63) u127 127),Z1402,Z1402⟩,⟨(R u109 Z2321 109),Z6228,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3276 64),Z7055,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z5059 u78 78),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1510 29),Z5711,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6500,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3545,(R Z7280 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z1107,(R (R Z5221 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u44 Z1835 44),(R Z5828 u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2810,Z6744,Z2810,Z2810⟩,⟨Z3877,(R Z7555 u116 116),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3889,Z7625,(R u65 Z19 65)⟩,⟨Z1116,Z5231,Z1116,Z1116⟩,⟨(R u98 Z1848 98),(R (R (R Z5836 u63 63) u103 103) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6752,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z244,Z4542,Z244,Z244⟩,⟨Z1236,Z5475,Z1236,Z1236⟩,⟨(R u109 Z2110 109),Z6050,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2995,(R Z6911 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4820 u72 72),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1407,Z5601,Z1407,Z1407⟩,⟨(R u109 Z2326 109),Z6248,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3281 64),(R Z7062 u116 116),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5093 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5724 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2579 49),Z6520,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3551,Z7307,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4038 u72 72),Z7703,(R u1 Z43 1)⟩,⟨Z1144,Z5275,Z1144,Z1144⟩,⟨Z1953,(R (R Z5862 u63 63) u127 127),Z1953,Z1953⟩,⟨Z2852,Z6794,Z2852,Z2852⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4706 u63 63) u127 127),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1307,(R (R Z5502 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2189,Z6090,Z2189,Z2189⟩,⟨(R Z3047 u127 127),Z6947,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z557,(R Z4846 u72 72),Z557,Z557⟩,⟨(R u12 Z1432 12),(R Z5629 u103 103),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2361 109),Z6354,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3357,Z7109,Z3357,Z3357⟩⟩,⟨⟨Z936,(R Z5124 u78 78),Z936,Z936⟩,⟨(R u64 Z1624 64),Z5750,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2652 u20 20),(R Z6608 u116 116),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3618,Z7345,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4202,(R Z7806 u116 116),(R u1 Z99 1)⟩,⟨Z1180,(R (R Z5309 u63 63) u127 127),Z1180,Z1180⟩,⟨Z1996,Z5966,Z1996,Z1996⟩,⟨(R (R Z2891 u116 116) u128 128),(R Z6833 u116 116),(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4765 u72 72) u78 78),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1348,Z5535,Z1348,Z1348⟩,⟨(R Z2240 u108 108),(R Z6146 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6983,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1477 29),Z5657,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),Z6414,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3455,(R Z7159 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5161 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 Z1756 98),Z5777,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2757,Z6680,Z2757,Z2757⟩,⟨Z3689,Z7493,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z139,Z4422,Z139,Z139⟩,⟨Z1209,Z5445,Z1209,Z1209⟩,⟨Z2044,Z6012,Z2044,Z2044⟩,⟨Z2970,Z6887,Z2970,Z2970⟩⟩,⟨⟨(R Z378 u16 16),(R Z4802 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1383,Z5569,Z1383,Z1383⟩,⟨(R u45 Z2300 45),Z6191,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7025 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4893 u63 63) u72 72) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R Z6470 u116 116),Z2522,Z2522⟩,⟨Z3503,Z7236,Z3503,Z3503⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5187 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5806 u63 63) u127 127),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2780,(R Z6725 u116 116),Z2780,Z2780⟩,⟨Z3823,Z7531,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3990 u72 72),Z7641,(R u65 Z24 65)⟩,⟨Z1125,Z5244,Z1125,Z1125⟩,⟨(R u45 Z1873 45),Z5844,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6758 u116 116),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z256,Z4582,Z256,Z256⟩,⟨(R u84 Z1245 84),(R (R Z5480 u63 63) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2128 109),Z6058,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,Z6918,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z513 12),(R Z4824 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1411,Z5606,Z1411,Z1411⟩,⟨(R u45 Z2332 45),Z6260,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R Z3288 u63 63) 64),Z7082,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5099 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z5735,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2590 49),Z6572,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3574,Z7312,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4130 u78 78),(R Z7720 u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1148,(R (R Z5284 u63 63) u127 127),Z1148,Z1148⟩,⟨(R u98 Z1962 98),Z5866,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2856,Z6804,Z2856,Z2856⟩⟩,⟨⟨Z308,Z4722,Z308,Z308⟩,⟨Z1322,Z5506,Z1322,Z1322⟩,⟨Z2209,Z6102,Z2209,Z2209⟩,⟨(R Z3051 u127 127),(R Z6953 u116 116),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4854 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1444 84),Z5635,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2393 45),Z6366,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3382,Z7114,Z3382,Z3382⟩⟩,⟨⟨(R Z959 u20 20),(R Z5135 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1644 80),Z5754,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2708 113),Z6620,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3645,Z7368,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4238,(R Z7834 u116 116),(R u1 Z103 1)⟩,⟨Z1187,Z5420,Z1187,Z1187⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R Z6850 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z356,(R Z4770 u72 72),Z356,Z356⟩,⟨Z1353,Z5542,Z1353,Z1353⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6156,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6988,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4873 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5667,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R Z6426 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,Z7180,Z3462,Z3462⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z5168 u78 78) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z5785 u63 63) u127 127),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2764,Z6684,Z2764,Z2764⟩,⟨Z3729,Z7504,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4458,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1216,Z5458,Z1216,Z1216⟩,⟨Z2049,Z6020,Z2049,Z2049⟩,⟨Z2978,Z6892,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),(R Z4806 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,Z5577,Z1391,Z1391⟩,⟨(R u109 Z2314 109),Z6202,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,Z7039,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z756 80),(R Z4898 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1503 29),Z5702,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2529 49),Z6478,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3528,Z7257,Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5191 u63 63) u78 78) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R (R Z5815 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2784,Z6732,Z2784,Z2784⟩,⟨Z3855,Z7536,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4006 u72 72),(R Z7661 u116 116),(R u65 Z29 65)⟩,⟨Z1134,Z5253,Z1134,Z1134⟩,⟨Z1924,(R (R Z5849 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u64 Z2842 64),Z6766,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z263,Z4614,Z263,Z263⟩,⟨(R u29 Z1266 29),Z5490,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u98 Z2170 98),Z6070,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3028,Z6923,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z522 12),(R Z4831 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),Z5610,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2336 45),(R Z6272 u116 116),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,Z7087,Z3320,Z3320⟩⟩,⟨⟨(R Z907 u20 20),(R Z5112 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2614 113),Z6584,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3591,Z7332,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4150 u78 78),(R Z7770 u116 116),(R u65 Z69 65)⟩,⟨Z1155,(R Z5289 u103 103),Z1155,Z1155⟩,⟨(R u98 Z1967 98),(R (R Z5870 u63 63) u127 127),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u64 Z2860 64),Z6816,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z321,(R (R Z4753 u72 72) u78 78),Z321,Z321⟩,⟨Z1330,(R (R Z5520 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2232,Z6118,Z2232,Z2232⟩,⟨(R u44 Z3055 44),(R Z6965 u116 116),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1452,Z5643,Z1452,Z1452⟩,⟨(R u109 Z2412 109),(R Z6378 u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3392,Z7124,Z3392,Z3392⟩⟩,⟨⟨(R u84 Z968 84),(R Z5145 u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5764 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2726 113),(R Z6658 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3671,Z7375,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4330,Z7846,(R u65 Z117 65)⟩,⟨Z1197,Z5427,Z1197,Z1197⟩,⟨Z2034,Z5988,Z2034,Z2034⟩,⟨(R u113 Z2934 113),Z6858,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z363,(R (R Z4776 u72 72) u103 103),Z363,Z363⟩,⟨Z1358,(R (R Z5558 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6170,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3082,(R Z7003 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4879 u72 72) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5682 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,Z7207,Z3488,Z3488⟩⟩,⟨⟨(R u84 Z1032 84),(R Z5174 u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1773,(R Z5792 u103 103),Z1773,Z1773⟩,⟨Z2772,Z6713,Z2772,Z2772⟩,⟨Z3793,Z7510,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4486,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1224 u20 20),(R (R Z5463 u63 63) u127 127),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2055,Z6032,Z2055,Z2055⟩,⟨Z2985,Z6897,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z460 12),(R Z4811 u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1396,(R (R Z5583 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z6218,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3208 u128 128),(R Z7047 u116 116),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z776,(R (R (R Z4902 u63 63) u72 72) u127 127),Z776,Z776⟩,⟨(R u29 Z1507 29),(R (R Z5706 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2555 113),Z6486,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3538,Z7268,Z3538,Z3538⟩⟩,⟨⟨Z1095,Z5216,Z1095,Z1095⟩,⟨(R u44 Z1826 44),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2797,Z6739,Z2797,Z2797⟩,⟨Z3868,Z7543,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4018 u72 72) u103 103),(R Z7673 u116 116),(R u1 Z36 1)⟩,⟨Z1140,(R Z5269 u103 103),Z1140,Z1140⟩,⟨Z1948,Z5854,Z1948,Z1948⟩,⟨Z2847,Z6771,Z2847,Z2847⟩⟩,⟨⟨Z292,(R (R (R Z4646 u63 63) u103 103) u127 127),Z292,Z292⟩,⟨(R u93 Z1287 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u98 Z2180 98),Z6082,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3035,Z6928,Z3035,Z3035⟩⟩,⟨⟨Z550,(R Z4838 u72 72),Z550,Z550⟩,⟨(R u12 Z1423 12),Z5618,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2356 109),Z6280,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,Z7092,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z922 84),(R Z5118 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1590 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2626 u116 116),Z6592,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3614,Z7339,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4178 u78 78),(R Z7785 u116 116),(R u1 Z89 1)⟩,⟨Z1167,(R (R Z5297 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1980,Z5954,Z1980,Z1980⟩,⟨Z2882,(R Z6823 u116 116),Z2882,Z2882⟩⟩,⟨⟨Z343,(R (R Z4758 u72 72) u78 78),Z343,Z343⟩,⟨Z1341,Z5527,Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z6128,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3060 44),Z6974,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4862 u72 72),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u29 Z1468 29),Z5648,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2470 80),Z6392,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3433,(R Z7146 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z5157 u78 78) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u98 Z1752 98),Z5772,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2749,(R Z6668 u116 116),Z2749,Z2749⟩,⟨Z3679,Z7393,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4350,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z5438,Z1201,Z1201⟩,⟨Z2039,Z6000,Z2039,Z2039⟩,⟨Z2958,Z6875,Z2958,Z2958⟩⟩,⟨⟨Z372,(R Z4782 u72 72),Z372,Z372⟩,⟨Z1374,(R Z5562 u103 103),Z1374,Z1374⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6184,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),Z7011,(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4886 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),Z5689,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z6458,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,Z7229,Z3495,Z3495⟩⟩,⟨⟨(R (R u84 Z1039 84) u116 116),(R Z5180 u78 78),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1791,Z5799,Z1791,Z1791⟩,⟨Z2776,Z6719,Z2776,Z2776⟩,⟨Z3799,Z7517,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4514,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1229,Z5470,Z1229,Z1229⟩,⟨Z2070,Z6038,Z2070,Z2070⟩,⟨Z2989,Z6905,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z475 12),(R Z4816 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1403,Z5587,Z1403,Z1403⟩,⟨(R u109 Z2322 109),Z6238,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3277 64),Z7056,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z5061 u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1527 93),Z5714,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2575,Z6504,Z2575,Z2575⟩,⟨Z3546,(R Z7281 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z1108,Z5223,Z1108,Z1108⟩,⟨(R u44 Z1836 44),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2811 u63 63),Z6745,(R Z2811 u63 63),(R Z2811 u63 63)⟩,⟨Z3878,Z7559,Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30707 ok30707)
