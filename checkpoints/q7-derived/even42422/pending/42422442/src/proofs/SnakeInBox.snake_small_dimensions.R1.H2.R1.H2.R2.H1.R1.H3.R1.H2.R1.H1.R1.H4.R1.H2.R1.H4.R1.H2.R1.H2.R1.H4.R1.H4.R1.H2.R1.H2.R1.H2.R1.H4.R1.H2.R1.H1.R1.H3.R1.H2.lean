import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s33177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 9002803832771928522790) (lf 57349)) (node (lf 10268893333) (lf 774711505823563816) (lf 10268893333) (lf 10268893333)) (node (lf 30239992635415) (lf 7896071240443822080028) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967054551) (lf 10403102742) (lf 14967054551) (lf 14967054551))) (node (node (lf 79791760533807327459983364) (lf 3391789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113757855906) (lf 12886237248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094074925) (lf 7379481348182792060968) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1044949473161969744) (lf 15101304989) (lf 15101304989))) (node (node (lf 9961448974183116652550) (lf 3490139) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11745452171) (lf 7895981161854204739600) (lf 11745452171) (lf 11745452171)) (node (lf 15503909065) (lf 109962840309806) (lf 15503909065) (lf 15503909065)) (node (lf 16443580645) (lf 9445669791436188024844) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004465157) (lf 9664225296) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781442908838841073806) (lf 95667712540696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730767) (lf 14227767372) (lf 16040730767) (lf 16040730767)) (node (lf 16309182643) (lf 130852890460196) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1335443) (lf 3293449) (lf 1335443) (lf 1335443)) (node (lf 1269899) (lf 864785690951942188) (lf 1269899) (lf 1269899)) (node (lf 100617327796375) (lf 7379454321087469649950) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 13154607172) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 6198790635083801870468) (lf 3359031) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427527) (lf 14227767331) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362592287) (lf 7896161319033439420456) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 6493920521460625080328) (lf 1843297) (lf 1843297))) (node (node (lf 11745222791) (lf 3309929) (lf 11745222791) (lf 11745222791)) (node (lf 90673421238059478307651596) (lf 100065222246416) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 7896071253637961613364) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 7969732108252646506510) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108257235077) (lf 963853888912908312) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318524526761) (lf 105563317338136) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085524113) (lf 882790748243132424) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443547861) (lf 130853695766576) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221568645) (lf 3326231) (lf 13221568645) (lf 13221568645)) (node (lf 10551816850382935736334) (lf 11677319203) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953493657) (lf 98966650126366) (lf 12953493657) (lf 12953493657)) (node (lf 15101272265) (lf 1044925283906158628) (lf 15101272265) (lf 15101272265))) (node (node (lf 24740957888523) (lf 3178821) (lf 24740957888523) (lf 24740957888523)) (node (lf 57727649128457) (lf 83572547584016) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187619047702576) (lf 98967589650476) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564909264) (lf 7969732104954111623176) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10035389090457605734408) (lf 3309941) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8707655931444491223180) (lf 6346382606463792283672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 7896107283534492270646) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353596925313064) (lf 130851816718356) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 47830836387863) (lf 900805692213452828) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 86871887822876) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 936833944040112140) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023657) (lf 135254426697816) (lf 2023657) (lf 2023657)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 10134560903) (lf 10134560903)) (node (lf 1400995) (lf 900819991971561526) (lf 1400995) (lf 1400995)) (node (lf 417835) (lf 1008893184392658974) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 936845489918836784) (lf 1827027) (lf 1827027))) (node (node (lf 95118293082253) (lf 3391829) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289445) (lf 7822131135164449013776) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336097181701) (lf 7896161321232462676012) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892515) (lf 7674485122781442850828) (lf 1892515) (lf 1892515))) (node (node (lf 936845489248239752) (lf 3539327) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 61026049777679) (lf 86871619387416) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 963875879145537600) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 140747555733526) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782210711) (lf 819741998096760862) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464594523139899412) (lf 783712102170083356) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9003002018649834406084) (lf 1044920335231418382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753864720572) (lf 8560036937906308562980) (lf 140753864720572) (lf 140753864720572))))) (node (node (node (node (lf 548871) (lf 3260675) (lf 8560262135479863541828) (lf 548871)) (node (lf 14563877015) (lf 900812289283219496) (lf 14563877015) (lf 14563877015)) (node (lf 11437260579116744491030) (lf 8265042150715703230492) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16577650839) (lf 882790749182656534) (lf 16577650839) (lf 16577650839))) (node (node (lf 79791760605869320014209028) (lf 3359023) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1368103) (lf 963880277192015939) (lf 1368103) (lf 1368103)) (node (lf 12953559213) (lf 7822230227550390878248) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 1071975468972752984) (lf 6510338135) (lf 6510338135))) (node (node (lf 9731956875) (lf 3408225) (lf 9731956875) (lf 9731956875)) (node (lf 26941055131685) (lf 783705505100316688) (lf 26941055131685) (lf 26941055131685)) (node (lf 1892487) (lf 7896161322331974303790) (lf 1892487) (lf 1892487)) (node (lf 15906676933) (lf 6051207674188580175886) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840616371656237074) (lf 774708756306296856) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1450033) (lf 98966247473176) (lf 1450033) (lf 1450033)) (node (lf 1958031) (lf 8265105231896812109908) (lf 1958031) (lf 1958031)) (node (lf 1675403390463148084) (lf 107763280150566) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 1409359877) (lf 3293453) (lf 1409359877) (lf 1409359877)) (node (lf 10478164998020038606868) (lf 1008900885470511148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 135801968320663) (lf 6715389548831227346974) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210304249880) (lf 15570526312) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 7379454317793767399558) (lf 3359035) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8486322021408760414342) (lf 14362001475) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 516151) (lf 117659019165736) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537232) (lf 90169080578056) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9346855575561) (lf 3244397) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318390292621) (lf 105562780467216) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 8265042163909842763828) (lf 14027399365) (lf 14027399365)) (node (lf 1958119) (lf 6494001589552452780046) (lf 1958119) (lf 1958119))) (node (node (lf 117110136283269) (lf 10201096216) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318524493969) (lf 954846689524023320) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150867) (lf 1071941932593037320) (lf 14430150867) (lf 14430150867)) (node (lf 7986896951) (lf 114362363281476) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 11074183301) (lf 11074183301)) (node (lf 855771350710796430) (lf 819754092724666420) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1482905) (lf 8264961087021922041886) (lf 1482905) (lf 1482905)) (node (lf 778333) (lf 1107975678689460260) (lf 778333) (lf 778333))) (node (node (lf 42334217707533) (lf 3293509) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318121824421) (lf 6715317483540607893520) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441222253865320496) (lf 100067101294636) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 827459) (lf 7674638242969750470664) (lf 827459) (lf 827459))) (node (node (lf 97316511015049) (lf 3252619) (lf 97316511015049) (lf 97316511015049)) (node (lf 1433647) (lf 7379400274593406222360) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 12214435894) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 6493992585651732906004) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 84023517546404981246148614) (lf 963856087935901724) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 92487031301390908245950482) (lf 7822176177757792567324) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726246480931749908) (lf 1071941932861472780) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105589) (lf 140753058660456) (lf 2105589) (lf 2105589)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 11208351879) (lf 11208351879)) (node (lf 55528894308389) (lf 954863182198366262) (lf 55528894308389) (lf 55528894308389)) (node (lf 1548459) (lf 116558836432926) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1071953478740197424) (lf 1728667) (lf 1728667))) (node (node (lf 774698310208405636) (lf 3539285) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879653513) (lf 6715371526736136437776) (lf 11879653513) (lf 11879653513)) (node (lf 97926681115941660810297348) (lf 810743595539005486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1089999768121016482) (lf 7674512144379207122956) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 10134659219) (lf 734172510832263184) (lf 10134659219) (lf 10134659219)) (node (lf 97318524510351) (lf 7895963151853741735960) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 8265096213702441074752) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 8560027923010472411158) (lf 7449960495) (lf 7449960495))) (node (node (lf 7896026202252887867526) (lf 900809546275553310) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11363716799950764670996) (lf 6715425576528734748700) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9003002017000365523092) (lf 698140415546802196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8658018399) (lf 9002803831672416895012) (lf 8658018399) (lf 8658018399))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 14563877001) (lf 11274838056) (lf 14563877001) (lf 14563877001)) (node (lf 11437512784544503480342) (lf 1008892084881031196) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106603593) (lf 1071941933532561430) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 110510650499205) (lf 3244337) (lf 110510650499205) (lf 110510650499205)) (node (lf 88859811084653856798556166) (lf 117653516156995) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685058205) (lf 8264961092519480180776) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 1108016360619688046) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926672416805) (lf 6715425569931664982032) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852101) (lf 117659421818926) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 96766553096206) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 819738699561877528) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622121) (lf 7896026202248525037592) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535388905489) (lf 698134917183275016) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007283) (lf 130853024677926) (lf 2007283) (lf 2007283)))) (node (node (node (lf 2483134469) (lf 3326223) (lf 2483134469) (lf 2483134469)) (node (lf 121506572181645) (lf 819750800632234030) (lf 121506572181645) (lf 121506572181645)) (node (lf 12282405017) (lf 7822194193255813709854) (lf 12282405017) (lf 12282405017)) (node (lf 15101272279) (lf 16375832692) (lf 15101272279) (lf 15101272279))) (node (node (lf 2885787659) (lf 3350935) (lf 2885787659) (lf 2885787659)) (node (lf 22542605918217) (lf 5756068777307456864272) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575607) (lf 783720898263105580) (lf 12953575607) (lf 12953575607)) (node (lf 12987084341976450662480) (lf 114358336749576) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 44531361898505) (lf 3244399) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318390243469) (lf 109960827043856) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564335817) (lf 116560312827956) (lf 14564335817) (lf 14564335817)) (node (lf 1892519) (lf 6493929535256949604372) (lf 1892519) (lf 1892519))) (node (node (lf 7822230218758660702340) (lf 774708756574732316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766673) (lf 8265096191712208519192) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 698136016963354636) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 135253084520516) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1105927) (lf 3440925) (lf 1105927) (lf 1105927)) (node (lf 8191210140077751713934) (lf 954862087988478004) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1384601) (lf 7822284265248361283614) (lf 1384601) (lf 1384601)) (node (lf 778315) (lf 936839992360697894) (lf 778315) (lf 778315))) (node (node (lf 80999653353768227677749252) (lf 3391821) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879653543) (lf 7822122127965194256400) (lf 11879653543) (lf 11879653543)) (node (lf 17248559281) (lf 8265006130714777223212) (lf 17248559281) (lf 17248559281)) (node (lf 942115) (lf 8560172030501967134728) (lf 942115) (lf 942115))) (node (node (lf 114908697043081) (lf 3187075) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189316623) (lf 8264843990133075312664) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 9002758786880050085908) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985504407) (lf 10940022812) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 6715389547731715719196) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 698140415144149006) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248887001) (lf 134156391448686) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1368199) (lf 3162407) (lf 1368199) (lf 1368199)) (node (lf 88255274414894044026257412) (lf 12215148598) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564827) (lf 6420241649148895789096) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 936856485035114564) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 8560081976655523119240) (lf 8264898028930557345808) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125358554284229) (lf 7822239238048180518958) (lf 125358554284229) (lf 125358554284229)) (node (lf 7047258149) (lf 130851279847436) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161207443) (lf 783715955024183312) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221927) (lf 7084324427007554584600) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 123158187999296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 7969786155846221561878) (lf 16040911023) (lf 16040911023))) (node (node (lf 13745439023113) (lf 954852741804097566) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702322573461) (lf 98966515908636) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587159) (lf 792718756500865044) (lf 48934106587159) (lf 48934106587159)) (node (lf 1720439936224313406) (lf 9076680879959936892964) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 253979) (lf 810742501865848876) (lf 253979) (lf 253979)) (node (lf 12819292327) (lf 116558702215196) (lf 12819292327) (lf 12819292327)) (node (lf 48934106505241) (lf 11007123492) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 92919001391241) (lf 3424565) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218610196615) (lf 963886874261880867) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548445) (lf 7822320299542938452008) (lf 1548445) (lf 1548445)) (node (lf 15101321375) (lf 78074452492296) (lf 15101321375) (lf 15101321375))) (node (node (lf 10671480971) (lf 3178857) (lf 10671480971) (lf 10671480971)) (node (lf 59926403915789) (lf 98965710602256) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 100067638165556) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 135249460641806) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136283283) (lf 900803493190197272) (lf 117110136283283) (lf 117110136283283)) (node (lf 26941055115281) (lf 864774696439644184) (lf 26941055115281) (lf 26941055115281)) (node (lf 1513262256791027728) (lf 10402988040) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2007269) (lf 114361021104176) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 4630814725) (lf 4630814725)) (node (lf 990895282651873420) (lf 95668450983982) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581239) (lf 6715425577628246376478) (lf 1581239) (lf 1581239)) (node (lf 15101272277) (lf 747687708499165220) (lf 15101272277) (lf 15101272277))) (node (node (lf 13624254603) (lf 3473729) (lf 13624254603) (lf 13624254603)) (node (lf 57727112241161) (lf 7084234350616960499728) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819292319) (lf 7084360466799689891884) (lf 12819292319) (lf 12819292319)) (node (lf 9445746397716005191888) (lf 134149546344456) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 44533509398541) (lf 3178869) (lf 44533509398541) (lf 44533509398541)) (node (lf 103915460010125) (lf 8265096187314162008080) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270217) (lf 7822284278442500816950) (lf 14564270217) (lf 14564270217)) (node (lf 1621353597059760168) (lf 107762072190996) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 17044108140563) (lf 819744752848519196) (lf 17044108140563) (lf 17044108140563)) (node (lf 864788446912544912) (lf 123155503644696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 64327403610181) (lf 738675560435449868) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896681) (lf 130855843250256) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 1543626759) (lf 1543626759)) (node (lf 352291) (lf 12080930868) (lf 352291) (lf 352291)) (node (lf 499755) (lf 900806791993557022) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 1098969578946330662) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743115) (lf 3539277) (lf 95117487743115) (lf 95117487743115)) (node (lf 15637749927) (lf 6715326490739862650896) (lf 15637749927) (lf 15637749927)) (node (lf 680003) (lf 954857684640301100) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 8707836055084459556872) (lf 1990885) (lf 1990885))) (node (node (lf 936828446616682632) (lf 3383707) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 61026049810471) (lf 7084261376612771282968) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 7822320312737077985344) (lf 1663115) (lf 1663115)) (node (lf 59930564993069) (lf 114359276273686) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615985488019) (lf 783715955963707422) (lf 100615985488019) (lf 100615985488019)) (node (lf 29140480991253) (lf 94568469331996) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 792718756098211854) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153056760913527000) (lf 140753998184566) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517145063557) (lf 105558217089088) (lf 99517145063557) (lf 99517145063557)) (node (lf 855787295240175770) (lf 7822194198753371848744) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820701) (lf 1071964473856475204) (lf 6241820701) (lf 6241820701))) (node (node (lf 25840603750411) (lf 3359067) (lf 25840603750411) (lf 25840603750411)) (node (lf 7181017131) (lf 7084324422609508073488) (lf 7181017131) (lf 7181017131)) (node (lf 125358554259588) (lf 7822284274044454305838) (lf 125358554259588) (lf 125358554259588)) (node (lf 7852564549) (lf 7674584201973245181964) (lf 7852564549) (lf 7852564549))) (node (node (lf 29139004465171) (lf 900799095143686160) (lf 29139004465171) (lf 29139004465171)) (node (lf 131404458746023) (lf 94568200896536) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027415695) (lf 116561655005256) (lf 14027415695) (lf 14027415695)) (node (lf 7986896979) (lf 114360215797796) (lf 7986896979) (lf 7986896979))) (node (node (lf 1261021641035644936) (lf 1008895937332641822) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16443154581) (lf 8264961085922410414108) (lf 16443154581) (lf 16443154581)) (node (lf 103367511432038939215151126) (lf 1044920335634071572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105537) (lf 7231916401692590342182) (lf 2105537) (lf 2105537)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 9076590809066900946982) (lf 90117)) (node (lf 119307280507029) (lf 783718705078321192) (lf 119307280507029) (lf 119307280507029)) (node (lf 65424633258023) (lf 8265006121918684200988) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577667287) (lf 738675561106538518) (lf 16577667287) (lf 16577667287))) (node (node (lf 79791760605864921497911300) (lf 3440941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 12885450816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074909) (lf 7895990182247599030312) (lf 4094074909) (lf 4094074909)) (node (lf 1810645) (lf 1071971070926241872) (lf 1810645) (lf 1810645))) (node (node (lf 9961448981879765196806) (lf 3539291) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 15772016811) (lf 94567664025616) (lf 15772016811) (lf 15772016811)) (node (lf 14430052487) (lf 954858784151928878) (lf 14430052487) (lf 14430052487)) (node (lf 15638241477) (lf 6124985643284297842702) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190509573) (lf 734172511369134104) (lf 46731190509573) (lf 46731190509573)) (node (lf 8781505959783715651726) (lf 7379508360984463310872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663119) (lf 1008923970718318668) (lf 1663119) (lf 1663119)) (node (lf 1108019665060905138) (lf 135250937036836) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 729663413244969092) (lf 3326217) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1286173) (lf 94568939356204) (lf 1286173) (lf 1286173)) (node (lf 135801968418983) (lf 7895963155152276619294) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691792317210438565960) (lf 13959913552) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 7379382255801213173892) (lf 3408183) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 14228414548) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 532543) (lf 8265096200508301541416) (lf 532543) (lf 532543)) (node (lf 53332690018385) (lf 7674512142180183867400) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11745353871) (lf 3342697) (lf 11745353871) (lf 11745353871)) (node (lf 90673421238057828838834188) (lf 7379562399781945344016) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 8265006135112823734324) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 8560027918612425900046) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626117) (lf 1008895936929988632) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783085) (lf 900803493458673688) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329702032) (lf 936833943771676680) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443547829) (lf 134152230699056) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 10000375941) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 11678277678) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581237) (lf 7084369466302363254814) (lf 1581237) (lf 1581237)) (node (lf 15101272217) (lf 1062939682415673380) (lf 15101272217) (lf 15101272217))) (node (node (lf 42333143932939) (lf 3195205) (lf 42333143932939) (lf 42333143932939)) (node (lf 10920688686960707141640) (lf 6198808649475800924176) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 11806492703664705601584) (lf 7084369473998944649260) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1153045214430691536) (lf 6494001586253917896712) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 79724190736521) (lf 3342709) (lf 79724190736521) (lf 79724190736521)) (node (lf 8707709976289488486540) (lf 6420169582758764707864) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906181) (lf 109963377180726) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 134150351650836) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832447000599) (lf 85767007789084) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 6346436651858344083484) (lf 3557187603) (lf 3557187603)) (node (lf 102762089264516544363790356) (lf 972862741059141644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023641) (lf 140751984918616) (lf 2023641) (lf 2023641)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 900819985864613942) (lf 1466531) (lf 1466531)) (node (lf 11584834534455200006170) (lf 10603823134) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827019) (lf 972874286937866288) (lf 1827019) (lf 1827019))) (node (node (lf 95118293049477) (lf 3424597) (lf 95118293049477) (lf 95118293049477)) (node (lf 11342749833) (lf 86871082516496) (lf 11342749833) (lf 11342749833)) (node (lf 97926681115943860034904130) (lf 116559775957036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 81373255860236) (lf 1990891) (lf 1990891))) (node (node (lf 1204243) (lf 98966985793588) (lf 1204243) (lf 1204243)) (node (lf 91276186993368266130636814) (lf 6641584554839210524696) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 1008911876090331200) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 6125057705276382412822) (lf 15906676909) (lf 15906676909))) (node (node (lf 6715326495144419672198) (lf 864780749256523806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363716799950764785700) (lf 7895990175650529263644) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8117540287063797563540) (lf 1071941932995690510) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753327849660) (lf 7231916400593078714404) (lf 140753327849660) (lf 140753327849660))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 8781623064364780814404) (lf 155659)) (node (lf 10268876937) (lf 92369916100648) (lf 10268876937) (lf 10268876937)) (node (lf 11437512784544503578662) (lf 109961632350236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571222) (lf 936833944711200790) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 110510650499207) (lf 3457327) (lf 110510650499207) (lf 110510650499207)) (node (lf 30239724216359) (lf 13422362691) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559197) (lf 8264952085320225423400) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 1098997066737025112) (lf 794719) (lf 794719))) (node (node (lf 87420906365063) (lf 3440993) (lf 87420906365063) (lf 87420906365063)) (node (lf 24741897609229) (lf 7822203192758487072784) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503908999) (lf 8265096203806836424750) (lf 15503908999) (lf 15503908999)) (node (lf 15906676901) (lf 6493929531958414721038) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840614172431630340) (lf 783715955561054232) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 26941189365801) (lf 7084369463003828371480) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071978771065159822) (lf 117661971955796) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13724904574675183108148) (lf 114360350015526) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 2483101701) (lf 2483101701)) (node (lf 10478164998020038606860) (lf 11544059948) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653868811560468630) (lf 7084324430306089467934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 15838961772) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 7379454317793767399556) (lf 3391803) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8486322024707295297670) (lf 15033172003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 123156577386536) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 91268592222216) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 26939175854093) (lf 3309933) (lf 26939175854093) (lf 26939175854093)) (node (lf 130304007577771) (lf 900799095412162576) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564270277) (lf 109963242962996) (lf 14564270277) (lf 14564270277)) (node (lf 16040911015) (lf 7674638246268285353998) (lf 16040911015) (lf 16040911015))) (node (node (lf 6641530511650192507012) (lf 734173611149213724) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783057) (lf 963853888912982040) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309199059) (lf 1098963530357309448) (lf 16309199059) (lf 16309199059)) (node (lf 7986667575) (lf 118760409858116) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221666949) (lf 3522841) (lf 13221666949) (lf 13221666949)) (node (lf 999886538786652302) (lf 864790095440904244) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953395353) (lf 100066161770526) (lf 12953395353) (lf 12953395353)) (node (lf 761939) (lf 1153011674963247140) (lf 761939) (lf 761939))) (node (node (lf 24740957888517) (lf 3342661) (lf 24740957888517) (lf 24740957888517)) (node (lf 11342766245) (lf 7084252365015470014480) (lf 11342766245) (lf 11342766245)) (node (lf 1441222253865304112) (lf 864785691555921964) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 843843) (lf 7969786148149640167432) (lf 843843) (lf 843843))) (node (node (lf 114908697059465) (lf 3277175) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189349415) (lf 702645109854011416) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035209) (lf 7896161326730020814902) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 6494001592850987663380) (lf 1925227) (lf 1925227))) (node (node (lf 87421443301523) (lf 963856087936163868) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282405043) (lf 8264898035527627112476) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400518164) (lf 1098963530625744908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443580633) (lf 130857722298476) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1171591) (lf 3260709) (lf 1171591) (lf 1171591)) (node (lf 88253503491431971867082756) (lf 1008906383028650038) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548443) (lf 8265105202209998159902) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1098975076504469552) (lf 1663131) (lf 1663131))) (node (node (lf 774704907479523466) (lf 3359063) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15637815465) (lf 7084306408210998558736) (lf 15637815465) (lf 15637815465)) (node (lf 97926681115943859833552900) (lf 8264952088618760306734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 90169349013516) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013707411) (lf 702640711203520528) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221931) (lf 8264898033328603856920) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947140) (lf 116561118134336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927727) (lf 8781388851895389683734) (lf 7449927727) (lf 7449927727))) (node (node (lf 7896026205551489900678) (lf 900806791725080606) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12148170917) (lf 7379508363183486566428) (lf 12148170917) (lf 12148170917)) (node (lf 9003002018649834291348) (lf 10403086356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1720445434319454270) (lf 9076590807967389319204) (lf 1720445434319454270) (lf 1720445434319454270))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 972861642219094152) (lf 783720896249823267) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104730988573316399126) (lf 10469605404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603545) (lf 1098963531296833558) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 92919001325701) (lf 3309873) (lf 92919001325701) (lf 92919001325701)) (node (lf 88859811120682653817520134) (lf 123151745384515) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548469) (lf 100066832859176) (lf 1548469) (lf 1548469)) (node (lf 778271) (lf 5239505895649074839560) (lf 778271) (lf 778271))) (node (node (lf 10671497359) (lf 3539297) (lf 10671497359) (lf 10671497359)) (node (lf 59926672416781) (lf 7084360451406527102992) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 123156980039726) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 114358739402766) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235091) (lf 864780748853870616) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941189333009) (lf 8264961083723387158552) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750395921) (lf 698136016694919176) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662517) (lf 135251071254566) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 4630618117) (lf 4630618117)) (node (lf 846763051944411276) (lf 864786796906020910) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1499317) (lf 7895981169550786134046) (lf 1499317) (lf 1499317)) (node (lf 123709622509721) (lf 16509747227) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 5033287691) (lf 3375425) (lf 5033287691) (lf 5033287691)) (node (lf 57727112241189) (lf 6346364587667236257808) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575599) (lf 8264925065921484406828) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976316444752) (lf 118756383326216) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 44533509398543) (lf 3285391) (lf 44533509398543) (lf 44533509398543)) (node (lf 130304007577765) (lf 954842291477512208) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 117659824472116) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 90169885884436) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957683957892) (lf 783715955829489692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751733905) (lf 116558433779736) (lf 106114751733905) (lf 106114751733905)) (node (lf 1089988771796639890) (lf 698139315498287116) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577781975) (lf 140750642741316) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1006706695) (lf 3473693) (lf 1006706695) (lf 1006706695)) (node (lf 1335331) (lf 963869282075697204) (lf 1335331) (lf 1335331)) (node (lf 864791196094234776) (lf 7896071241543333707806) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 680011) (lf 972868789379727398) (lf 680011) (lf 680011))) (node (node (lf 81000833945388945089052676) (lf 3440973) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121824393) (lf 85771570872336) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620231151792) (lf 105564659515436) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 106994141370981130044981282) (lf 7969930263337716285448) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114910844559501) (lf 3219847) (lf 114910844559501) (lf 114910844559501)) (node (lf 61026184060967) (lf 85772107743256) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181279307) (lf 117659958689846) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 7969786154746709934100) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171548823) (lf 10469531676) (lf 118208171548823) (lf 118208171548823)) (node (lf 16308953267) (lf 774704902915325980) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237829) (lf 10403037198) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105577) (lf 135255903092846) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 12214362166) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466539) (lf 7084324435803647606824) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 972885277557686299) (lf 6510321741) (lf 6510321741))) (node (node (lf 17043571204107) (lf 3539287) (lf 17043571204107) (lf 17043571204107)) (node (lf 1400875) (lf 92368640737296) (lf 1400875) (lf 1400875)) (node (lf 116561655931012) (lf 8264961095818015064110) (lf 116561655931012) (lf 116561655931012)) (node (lf 7852630117) (lf 135249326424076) (lf 7852630117) (lf 7852630117))) (node (node (lf 7748434236364146507923) (lf 810727101253836816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015240155279) (lf 774702703892070424) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939107644646129676) (lf 954873077803089992) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407344877742) (lf 91270471270436) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48929945346069) (lf 954849988058832926) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058213) (lf 7084369465202851627036) (lf 12685058213) (lf 12685058213)) (node (lf 65426915254295) (lf 882790749048438804) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105473) (lf 8560262117887677497380) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 1286299) (lf 819749701120606252) (lf 1286299) (lf 1286299)) (node (lf 12282290327) (lf 8265105201110486532124) (lf 12282290327) (lf 12282290327)) (node (lf 53332287332425) (lf 11141341222) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 110511187435657) (lf 3473717) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005338443943) (lf 963886874261880899) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564735) (lf 109962437656616) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 6493893499862860808200) (lf 1827031) (lf 1827031))) (node (node (lf 11745222795) (lf 3211625) (lf 11745222795) (lf 11745222795)) (node (lf 90671650296583557193433100) (lf 7084369458605781860368) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259970569) (lf 7379562419573154644020) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 140747018862606) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657349) (lf 83567984533528) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416605713) (lf 7822284261949826400280) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206729) (lf 738675560167014408) (lf 15101206729) (lf 15101206729)) (node (lf 2007253) (lf 118759067680816) (lf 2007253) (lf 2007253)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 9463472261) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 95662612439086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12282306713) (lf 7379508364282998194206) (lf 12282306713) (lf 12282306713)) (node (lf 123709622493337) (lf 792723704772952100) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 11476787339) (lf 3506497) (lf 11476787339) (lf 11476787339)) (node (lf 26940786647049) (lf 7379382255796850196496) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819226783) (lf 7379508371979579588652) (lf 12819226783) (lf 12819226783)) (node (lf 1013431976714764496) (lf 135249057988616) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44533509398537) (lf 3195253) (lf 44533509398537) (lf 44533509398537)) (node (lf 130303739076749) (lf 116557896908816) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 7896071254737473241142) (lf 15638012041) (lf 15638012041)) (node (lf 13282128667113555558440) (lf 114359142055956) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47830433718291) (lf 819740898585133084) (lf 47830433718291) (lf 47830433718291)) (node (lf 864788446912512144) (lf 7379409283991684235292) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 48933972254741) (lf 747682759690207244) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 134154378182736) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 2617368583) (lf 2617368583)) (node (lf 417827) (lf 12080144436) (lf 417827) (lf 417827)) (node (lf 499739) (lf 7896107270340352737310) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 1107976778201088038) (lf 1810643) (lf 1810643))) (node (node (lf 95118293049483) (lf 3178833) (lf 95118293049483) (lf 95118293049483)) (node (lf 128104447402121) (lf 7084261372214724771856) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 963864884029259820) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8781623031379431981064) (lf 1876131) (lf 1876131))) (node (node (lf 7674638247921714299016) (lf 3408255) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 61026049810447) (lf 711652309108768792) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772246155) (lf 8265042170506912530496) (lf 15772246155) (lf 15772246155)) (node (lf 1639370194860933196) (lf 118757322850326) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 118208171532435) (lf 810737553727979550) (lf 118208171532435) (lf 118208171532435)) (node (lf 64324987412517) (lf 6641611578635998052380) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 882790748645785614) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248985325) (lf 6494001601647080685604) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 40134926016521) (lf 3375401) (lf 40134926016521) (lf 40134926016521)) (node (lf 99517413499013) (lf 954868679756505152) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575925) (lf 8264916056523206393896) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 1098986071620747332) (lf 6241755165) (lf 6241755165))) (node (node (lf 25840603750407) (lf 3391835) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745468587) (lf 7379472327789397770256) (lf 11745468587) (lf 11745468587)) (node (lf 1761481) (lf 7896071250339426730030) (lf 1761481) (lf 1761481)) (node (lf 7852564517) (lf 8560027917512914272268) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004497941) (lf 954842291477438480) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 783709903146827800) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827025) (lf 117661166649416) (lf 1827025) (lf 1827025)) (node (lf 7986896947) (lf 118758262374436) (lf 7986896947) (lf 7986896947))) (node (node (lf 1261056275853262868) (lf 1008893184392585246) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 134702322458773) (lf 100066027552796) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856315822102) (lf 1071941933398343700) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 17248821441) (lf 7674638259462424887334) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 8560262118987189125158) (lf 155653)) (node (lf 10268893321) (lf 864783498371137576) (lf 10268893321) (lf 10268893321)) (node (lf 65424633258007) (lf 105563585773596) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384919) (lf 747682760361295894) (lf 14564384919) (lf 14564384919))) (node (node (lf 79791760605869319544422404) (lf 3457325) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 109956263641155) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094009373) (lf 8264925063722461151272) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1153035864219058256) (lf 14832803997) (lf 14832803997))) (node (node (lf 87420906365067) (lf 3318163) (lf 87420906365067) (lf 87420906365067)) (node (lf 8633859947400709554314) (lf 7084333429808762830864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1892567) (lf 963865983540887598) (lf 1892567) (lf 1892567)) (node (lf 15638241445) (lf 8781316789903305113614) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801187861) (lf 702645109250031640) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715618958) (lf 810731500911099928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958111) (lf 14362001484) (lf 1958111) (lf 1958111)) (node (lf 2007157) (lf 140748495257636) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 10478020865789331144716) (lf 954857689941966892) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015642742935) (lf 92369580261406) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691760790363645214744) (lf 14496235547) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 7379454313395251101828) (lf 3424567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707362447522) (lf 14227767363) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4228309039) (lf 116559507521576) (lf 4228309039) (lf 4228309039)) (node (lf 70925010313305) (lf 82472499068936) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 6420178585566483398790) (lf 3178861) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238059478307602444) (lf 7822284257551779889168) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12101532535098593321028) (lf 105565196386356) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1908967) (lf 9002749776382260445198) (lf 1908967) (lf 1908967))) (node (node (lf 117108525670533) (lf 10200834072) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318524526737) (lf 7822320290746845429784) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 972862740790706184) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 135251742343216) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 11074117765) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 11677491246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12148088985) (lf 7379517371482252951582) (lf 12148088985) (lf 12148088985)) (node (lf 14564270233) (lf 1071946881670430756) (lf 14564270233) (lf 14564270233))) (node (node (lf 24740957921293) (lf 3227973) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920940892388331929636) (lf 6346382602065745772560) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1441222253865320508) (lf 819749695282135084) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 843877) (lf 7674593206973476683784) (lf 843877) (lf 843877))) (node (node (lf 97316511015053) (lf 3162487) (lf 97316511015053) (lf 97316511015053)) (node (lf 8707709974640019669132) (lf 6715317487938654404632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 954863182198439990) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257833) (lf 135249863294996) (lf 15638257833) (lf 15638257833))) (node (node (lf 30238650327059) (lf 954852741669879836) (lf 30238650327059) (lf 30238650327059)) (node (lf 7717953587) (lf 6641584557038233780252) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400632852) (lf 1044920335097200652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248985321) (lf 130857453863016) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1122439) (lf 3178789) (lf 1122439) (lf 1122439)) (node (lf 1351717) (lf 100066497495094) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 7896161313535881281566) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1044931880975925296) (lf 1826971) (lf 1826971))) (node (node (lf 6346382602072256233604) (lf 3473749) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637749925) (lf 6346436645261274316816) (lf 15637749925) (lf 15637749925)) (node (lf 97926090784102505085681668) (lf 117659287601196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 6051198665889813790732) (lf 1925283) (lf 1925283))) (node (node (lf 1543675923) (lf 1335363) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943850287122169870) (lf 7379454317788934766616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 12885524544) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233580) (lf 6493992586751244533782) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7895918115861830975622) (lf 864777994370547742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363716799950764785684) (lf 8264925057125391384604) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9003002018649834406036) (lf 1098963530759962638) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134156258083004) (lf 7969786163542802956324) (lf 134156258083004) (lf 134156258083004))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 9445705857616602398800) (lf 77978150488493595035746308)) (node (lf 119307280490633) (lf 1008898686447255592) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437512784544503578646) (lf 954848888547278876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 972862741730230294) (lf 1777753) (lf 1777753))) (node (node (lf 84122371432581) (lf 3178801) (lf 84122371432581) (lf 84122371432581)) (node (lf 88858040197222780681601030) (lf 116559171977292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581245) (lf 98967321215016) (lf 1581245) (lf 1581245)) (node (lf 6510338079) (lf 1071984265065775208) (lf 6510338079) (lf 6510338079))) (node (node (lf 96216999387271) (lf 3473761) (lf 96216999387271) (lf 96216999387271)) (node (lf 59926403964965) (lf 8264925050528321617936) (lf 59926403964965) (lf 59926403964965)) (node (lf 126458200129670) (lf 116559910174766) (lf 126458200129670) (lf 126458200129670)) (node (lf 16443547845) (lf 90169483231246) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371656237060) (lf 810737553325326360) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416622125) (lf 819738700165857304) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 118758396592166) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 4630585349) (lf 4630585349)) (node (lf 85837127663780156267462668) (lf 11543273516) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953510069) (lf 7379472335485979164702) (lf 12953510069) (lf 12953510069)) (node (lf 14564384981) (lf 15972810779) (lf 14564384981) (lf 14564384981))) (node (node (lf 1138699) (lf 3473723) (lf 1138699) (lf 1138699)) (node (lf 1384489) (lf 15033720928) (lf 1384489) (lf 1384489)) (node (lf 516143) (lf 6641611587432091074604) (lf 516143) (lf 516143)) (node (lf 12987084341976450695256) (lf 96766150443016) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 44531361898509) (lf 3342701) (lf 44531361898509) (lf 44531361898509)) (node (lf 130303739125901) (lf 7822320286348798918672) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012101) (lf 954862082686812212) (lf 15638012101) (lf 15638012101)) (node (lf 2023655) (lf 9076590795872761413646) (lf 2023655) (lf 2023655))) (node (node (lf 7822122132367603810436) (lf 711654507528044572) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 1008889885857775640) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916691) (lf 1107970729612066824) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 130855037943876) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221798021) (lf 3375389) (lf 13221798021) (lf 13221798021)) (node (lf 999903581552459926) (lf 98966985867316) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581225) (lf 7379562407478526738462) (lf 1581225) (lf 1581225)) (node (lf 761931) (lf 792724804284579878) (lf 761931) (lf 761931))) (node (node (lf 42333143932933) (lf 3457353) (lf 42333143932933) (lf 42333143932933)) (node (lf 92919941079177) (lf 7379400270195359711248) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575601) (lf 7822284272944942678060) (lf 12953575601) (lf 12953575601)) (node (lf 876611) (lf 8560081958509419560968) (lf 876611) (lf 876611))) (node (node (lf 114910844559503) (lf 3342711) (lf 114910844559503) (lf 114910844559503)) (node (lf 26941189349391) (lf 7822122132363240767512) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906121) (lf 8265096208204882935862) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 7231871355800711905300) (lf 7449976939) (lf 7449976939))) (node (node (lf 118207768879251) (lf 1008895937198424092) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 92369446043676) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1107970729880502284) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007273) (lf 135255768875116) (lf 2007273) (lf 2007273)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 11208417415) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 1008906378532118582) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564851) (lf 117658348077086) (lf 1564851) (lf 1564851)) (node (lf 999920077649821850) (lf 1107982275759226928) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 774704907278172292) (lf 3408215) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 128104984289417) (lf 7379454313390888255504) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111478853765) (lf 98967723868206) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 96766418878476) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161191059) (lf 774708755769425936) (lf 14161191059) (lf 14161191059)) (node (lf 105015240155303) (lf 92369177608216) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 8265105220901695832128) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648378493627318318) (lf 9002749780780306956310) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7896026205551422750854) (lf 89620801486878) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170901) (lf 810733699934355484) (lf 12148170901) (lf 12148170901)) (node (lf 1761367) (lf 738675560972320788) (lf 1761367) (lf 1761367)) (node (lf 1720445434319323198) (lf 9445525689442251440164) (lf 1720445434319323198) (lf 1720445434319323198))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 1269787) (lf 783720904101576748) (lf 1269787) (lf 1269787)) (node (lf 12282388647) (lf 7896161312436369653788) (lf 12282388647) (lf 12282388647)) (node (lf 53332287348809) (lf 1107970730551590934) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 110511187370117) (lf 3277107) (lf 110511187370117) (lf 110511187370117)) (node (lf 88859811120685952352403462) (lf 1335372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12684992669) (lf 8265006128515753967656) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 6493884492663606050824) (lf 15101321431) (lf 15101321431))) (node (node (lf 11745239183) (lf 3162467) (lf 11745239183) (lf 11745239183)) (node (lf 33538124849165) (lf 7822230214356251344912) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120437257) (lf 7084369478396991160372) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 118756785979406) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 864774695835664408) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622097) (lf 100065759117336) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750363153) (lf 698139315229851656) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662549) (lf 140748629475366) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 2483200005) (lf 2483200005)) (node (lf 990878240020267148) (lf 900815593925050414) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953510057) (lf 94568603549726) (lf 12953510057) (lf 12953510057)) (node (lf 14564384969) (lf 16510050422) (lf 14564384969) (lf 14564384969))) (node (node (lf 9597722763) (lf 3408193) (lf 9597722763) (lf 9597722763)) (node (lf 26940786663433) (lf 6641512492847125954576) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575583) (lf 95669054717996) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 127552476479496) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 26939175837705) (lf 3342703) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915728511117) (lf 1008885487811264528) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399305) (lf 123157382692916) (lf 14027399305) (lf 14027399305)) (node (lf 57731139051561) (lf 91269397528596) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7822230220957885309060) (lf 810737553593761820) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864788446912544936) (lf 8265105198911463276568) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1744981) (lf 698140415009931276) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 118761215164496) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 1543577607) (lf 1543577607)) (node (lf 303139) (lf 1008905283517022260) (lf 303139) (lf 303139)) (node (lf 516157) (lf 8265006123018195828766) (lf 516157) (lf 516157)) (node (lf 614427) (lf 1044926383417786406) (lf 614427) (lf 614427))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104984289447) (lf 6346391609265000529936) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 900814488574951468) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581))) (node (node (lf 114910844559497) (lf 3416479) (lf 114910844559497) (lf 114910844559497)) (node (lf 61026184060943) (lf 6641539518842936737816) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167996939) (lf 123157516910646) (lf 5167996939) (lf 5167996939)) (node (lf 1071986469458493610) (lf 90170020102166) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118207768879239) (lf 756694358199435294) (lf 118207768879239) (lf 118207768879239)) (node (lf 8929043885775664726162) (lf 7895981168451274506268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510599237781) (lf 738675560569667598) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105561) (lf 140753461313646) (lf 2105561) (lf 2105561)))) (node (node (node (lf 40133852209157) (lf 3227943) (lf 40133852209157) (lf 40133852209157)) (node (lf 95119098552453) (lf 900825483422752832) (lf 95119098552453) (lf 95119098552453)) (node (lf 1466523) (lf 7379472340983537303592) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 972885282054144068) (lf 6510321693) (lf 6510321693))) (node (node (lf 17043571204103) (lf 3211609) (lf 17043571204103) (lf 17043571204103)) (node (lf 3154485291) (lf 6420241635954756255760) (lf 3154485291) (lf 3154485291)) (node (lf 125357748953220) (lf 100067235512366) (lf 125357748953220) (lf 125357748953220)) (node (lf 7315693637) (lf 140746884644876) (lf 7315693637) (lf 7315693637))) (node (node (lf 1220629) (lf 810737552788455440) (lf 1220629) (lf 1220629)) (node (lf 131404458762415) (lf 7822194189957278826520) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114897932) (lf 13422395464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986913395) (lf 96768029491236) (lf 7986913395) (lf 7986913395))) (node (node (lf 48929945346057) (lf 963857187447529502) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148056213) (lf 819740899189112860) (lf 12148056213) (lf 12148056213)) (node (lf 12618104422856315822162) (lf 936833944576983060) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8657838145) (lf 8781695104366632828964) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204363) (lf 3227913) (lf 1204363) (lf 1204363)) (node (lf 1302683) (lf 864785690750451747) (lf 1302683) (lf 1302683)) (node (lf 16577388711) (lf 117658213859356) (lf 16577388711) (lf 16577388711)) (node (lf 53332287332377) (lf 11812429872) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 110512261177481) (lf 3506485) (lf 110512261177481) (lf 110512261177481)) (node (lf 100617059360903) (lf 1008922875703066708) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592311) (lf 1008898681950797864) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 7674485120582419595272) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938911367) (lf 3228009) (lf 96217938911367) (lf 96217938911367)) (node (lf 90673421238059478307651620) (lf 7822239221555506102288) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333810761) (lf 864790089602433076) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 6125057700878335901710) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339658901) (lf 954852741401444376) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416572945) (lf 7896071238244798824472) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027399313) (lf 747682759421771784) (lf 14027399313) (lf 14027399313)) (node (lf 2007221) (lf 127555160834096) (lf 2007221) (lf 2007221)))) (node (node (node (lf 10000343173) (lf 3162391) (lf 10000343173) (lf 10000343173)) (node (lf 1302559) (lf 954858789453594670) (lf 1302559) (lf 1302559)) (node (lf 1499305) (lf 810734799445983262) (lf 1499305) (lf 1499305)) (node (lf 119311307448473) (lf 882795697320525860) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57727649128485) (lf 684626313297985552) (lf 57727649128485) (lf 57727649128485)) (node (lf 864796144030826654) (lf 810742496027377708) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564942040) (lf 140746616209416) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10035244958226898321416) (lf 3228021) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 6936768500368374268044) (lf 117657408552976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013061) (lf 8265006136212335362102) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282128667113555558440) (lf 118757188632596) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 17044108140551) (lf 864780749122306076) (lf 17044108140551) (lf 17044108140551)) (node (lf 864788446778294416) (lf 711654508132024348) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 64327403610133) (lf 792718755963994124) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001705) (lf 135253889826896) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 2617434119) (lf 2617434119)) (node (lf 1351843) (lf 864791194952532022) (lf 1351843) (lf 1351843)) (node (lf 516147) (lf 109961766567966) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1153012774474874918) (lf 1810635) (lf 1810635))) (node (node (lf 86321394720901) (lf 3244369) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879653541) (lf 7379409277394614468624) (lf 11879653541) (lf 11879653541)) (node (lf 46734412161093) (lf 1008900880974053420) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 78074720927756) (lf 1925351) (lf 1925351))) (node (node (lf 936845489248256140) (lf 3441023) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34637770711055) (lf 7822131139562495524888) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 109964048269376) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639370194860933164) (lf 130851950936086) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 100615985488007) (lf 810734798842003486) (lf 100615985488007) (lf 100615985488007)) (node (lf 64325524299813) (lf 6715398554930970476572) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510330671253) (lf 936833944174329870) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753864851676) (lf 7231871364596804927524) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 40134926082057) (lf 3457321) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692565637) (lf 963875879145463872) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575917) (lf 94569274638376) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 1107993270875504708) (lf 15101305045) (lf 15101305045))) (node (node (lf 81604190059559036492267526) (lf 3440987) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11611234443) (lf 774698305845559312) (lf 11611234443) (lf 11611234443)) (node (lf 1892553) (lf 8265006131814288850990) (lf 1892553) (lf 1892553)) (node (lf 6778560549) (lf 6494001588452941152268) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190542357) (lf 963849490866397200) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010555477762724118670) (lf 7895990173451506008088) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1958097) (lf 123158724870216) (lf 1958097) (lf 1958097)) (node (lf 16577896691) (lf 127554355527716) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056275853246472) (lf 10940039198) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9002857884217955877012) (lf 864776895462899740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 1098963531162615828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248821441) (lf 7969786164642314584102) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 90119) (lf 3227907) (lf 9445615768031868780592) (lf 90119)) (node (lf 119307280507017) (lf 900812295390167080) (lf 119307280507017) (lf 119307280507017)) (node (lf 65424633159703) (lf 7822320292945868685340) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 792718756635082774) (lf 14430134423) (lf 14430134423))) (node (node (lf 79791760605869320014209030) (lf 3506477) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8412526040113556504708) (lf 954873077803057219) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559221) (lf 95668786282536) (lf 12953559221) (lf 12953559221)) (node (lf 1810589) (lf 1044953871208480856) (lf 1810589) (lf 1810589))) (node (node (lf 96216999387275) (lf 3375457) (lf 96216999387275) (lf 96216999387275)) (node (lf 1417261) (lf 7379481334988652527632) (lf 1417261) (lf 1417261)) (node (lf 1761415) (lf 11677564974) (lf 1761415) (lf 1761415)) (node (lf 16443613413) (lf 82472901722126) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980732527781374738436) (lf 711652308504789016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959233624260750) (lf 7822230218754297856024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826959) (lf 15033172044) (lf 1826959) (lf 1826959)) (node (lf 1675403390463279156) (lf 96768163708966) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 872488965) (lf 3244301) (lf 872488965) (lf 872488965)) (node (lf 10478164980977407000588) (lf 963864884028997667) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 135802505322663) (lf 6641602572536254922782) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438467608) (lf 14496784472) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 7379454317793297612932) (lf 3506487) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8486285992611741450374) (lf 14362632278) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228309023) (lf 8265105207707556298792) (lf 4228309023) (lf 4228309023)) (node (lf 70925010280529) (lf 6493929528659879837704) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1187857) (lf 3195245) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 8265006115321614434320) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101460473106039078920) (lf 7822320306140008218676) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15638257831) (lf 9076536752677232869390) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136348821) (lf 10939990040) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 109961363914776) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 1044920334828765192) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 140749300564016) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 13221601413) (lf 13221601413)) (node (lf 105014031999119) (lf 819754099167117364) (lf 105014031999119) (lf 105014031999119)) (node (lf 1482921) (lf 7822239229252087496734) (lf 1482921) (lf 1482921)) (node (lf 8265118743802991411352) (lf 1098968479434702884) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 42333143965709) (lf 3260741) (lf 42333143965709) (lf 42333143965709)) (node (lf 10920940892388331929608) (lf 6641530507245635469328) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 11806492703664705601584) (lf 7822239236948668891180) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 942181) (lf 7969741112153366380552) (lf 942181) (lf 942181))) (node (node (lf 114908697059469) (lf 3211639) (lf 114908697059469) (lf 114908697059469)) (node (lf 8707709976289488437388) (lf 7084252369413516525592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 1008906378532192310) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 140747421515796) (lf 15638241481) (lf 15638241481))) (node (node (lf 47832447049751) (lf 954848888547205148) (lf 47832447049751) (lf 47832447049751)) (node (lf 7717937171) (lf 7379454319987958022172) (lf 7717937171) (lf 7717937171)) (node (lf 102762974708232082422267924) (lf 1062934733606715404) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248985305) (lf 135255500439656) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 10134610055) (lf 10134610055)) (node (lf 29140078370853) (lf 954863187500105782) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548467) (lf 8265096195010743402526) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 1062946279485440048) (lf 1728715) (lf 1728715))) (node (node (lf 702640716170477700) (lf 3490133) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 128104447385737) (lf 6420223621556246741008) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681079912863791333380) (lf 123156845821996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 6493920523659648335884) (lf 1990819) (lf 1990819))) (node (node (lf 3422724115) (lf 734170311808974864) (lf 3422724115) (lf 3422724115)) (node (lf 97318524510375) (lf 7822176175558769311768) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162573) (lf 7896161332227578953792) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 7231862349700968775702) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551489900690) (lf 900806791724818462) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93091568025196665124454420) (lf 95667980976156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 1107970730014720014) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8658018415) (lf 8560081973902582349860) (lf 8658018415) (lf 8658018415))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 1106053) (lf 1106053)) (node (lf 14563877013) (lf 11275624488) (lf 14563877013) (lf 14563877013)) (node (lf 11437512780695877238806) (lf 963856087936237596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348821) (lf 1044920335768289302) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 92918464454789) (lf 3211569) (lf 92918464454789) (lf 92918464454789)) (node (lf 88859811120685952419553314) (lf 116553870311491) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12685058221) (lf 7896026211044618059816) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 1108013062084804712) (lf 778327) (lf 778327))) (node (node (lf 9731956871) (lf 3490145) (lf 9731956871) (lf 9731956871)) (node (lf 26941055082509) (lf 95667175669776) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 8265105211006091182126) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 91268994875406) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657363) (lf 810731500307120152) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941189365777) (lf 7822239225953552613400) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395977) (lf 123159664394326) (lf 53331750395977) (lf 53331750395977)) (node (lf 1675403389523623988) (lf 127554489745446) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 1409392645) (lf 1409392645)) (node (lf 103914386137229) (lf 810743601377476654) (lf 103914386137229) (lf 103914386137229)) (node (lf 12282405033) (lf 774706002426953758) (lf 12282405033) (lf 12282405033)) (node (lf 119311441764505) (lf 15973179502) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1006739467) (lf 3506491) (lf 1006739467) (lf 1006739467)) (node (lf 26940786663461) (lf 15033172035) (lf 26940786663461) (lf 26940786663461)) (node (lf 516127) (lf 7084333445201925619756) (lf 516127) (lf 516127)) (node (lf 12987084341976450695248) (lf 107761266884616) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 26939175854089) (lf 3162479) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915728511141) (lf 8265042144118633463824) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 12080218164) (lf 13490495625) (lf 13490495625)) (node (lf 16577781927) (lf 82473304375316) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957885309074) (lf 756694358065217564) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318390276241) (lf 10201169944) (lf 97318390276241) (lf 97318390276241)) (node (lf 16309215443) (lf 1153006725885853704) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 134153572876356) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 999903581552459918) (lf 98961147322420) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581209) (lf 864777994974527518) (lf 1581209) (lf 1581209)) (node (lf 778323) (lf 882796796832153638) (lf 778323) (lf 778323))) (node (node (lf 42334217805837) (lf 3375437) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402149) (lf 702640711807500304) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744817) (lf 7896071249239915102252) (lf 141300197744817) (lf 141300197744817)) (node (lf 942147) (lf 7969876220142187741192) (lf 942147) (lf 942147))) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (node (lf 61026184060971) (lf 7895909108658213191704) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443753096) (lf 116560447045686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 7969741118750436147220) (lf 16040960235) (lf 16040960235))) (node (node (lf 87421443301511) (lf 1008892084880957468) (lf 87421443301511) (lf 87421443301511)) (node (lf 16308936883) (lf 6641602571436743295004) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 698139315632504846) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007257) (lf 140753327095916) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1237127) (lf 3326245) (lf 1237127) (lf 1237127)) (node (lf 88255274414891845003001860) (lf 12214255651) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564843) (lf 123155906297886) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1153018272033013808) (lf 1810525) (lf 1810525))) (node (node (lf 774704907479523460) (lf 3424599) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15637749897) (lf 756683907336044560) (lf 15637749897) (lf 15637749897)) (node (lf 125908377182341) (lf 7084369475098456277038) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 114358605185036) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013723795) (lf 774698305241579536) (lf 12013723795) (lf 12013723795)) (node (lf 97318524477583) (lf 6715389545532692463640) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 117660629778496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943791) (lf 6494001593950499291158) (lf 16040943791) (lf 16040943791))) (node (node (lf 1253401) (lf 86866519416862) (lf 1253401) (lf 1253401)) (node (lf 134702322573477) (lf 8264952078723155656732) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254355) (lf 747682760227078164) (lf 65426915254355) (lf 65426915254355)) (node (lf 1720445433782452286) (lf 8781532974780047196196) (lf 1720445433782452286) (lf 1720445433782452286))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 237595) (lf 783720897659125804) (lf 237595) (lf 237595)) (node (lf 12282388631) (lf 8265096193911231774748) (lf 12282388631) (lf 12282388631)) (node (lf 53332287348761) (lf 11006148635) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110512261111941) (lf 3391797) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617059377319) (lf 622659) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548461) (lf 105564391079976) (lf 1548461) (lf 1548461)) (node (lf 1843423) (lf 7674476113383164837896) (lf 1843423) (lf 1843423))) (node (node (lf 96217938911371) (lf 3309923) (lf 96217938911371) (lf 96217938911371)) (node (lf 59927477723173) (lf 8264952072126085890064) (lf 59927477723173) (lf 59927477723173)) (node (lf 57730333745221) (lf 8264961099116549947444) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 130851414065166) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670547) (lf 900809545872900120) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 7379562404179991855128) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513254010118275088) (lf 698140414741495816) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16443662517) (lf 107763951239216) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 4630683653) (lf 4630683653)) (node (lf 990895282651873428) (lf 95662612267043) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953510041) (lf 95668115193886) (lf 12953510041) (lf 12953510041)) (node (lf 14564384921) (lf 17181139072) (lf 14564384921) (lf 14564384921))) (node (node (lf 11476770955) (lf 3440961) (lf 11476770955) (lf 11476770955)) (node (lf 57727649128487) (lf 6715299469142098378768) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819292335) (lf 6715425585324827770924) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 130851011411976) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 44531361882121) (lf 3482023) (lf 44531361882121) (lf 44531361882121)) (node (lf 130304007577741) (lf 9664299024) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143177) (lf 864791189114060854) (lf 15638143177) (lf 15638143177)) (node (lf 1621353597059760200) (lf 96766955749396) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1237015) (lf 810733699330375708) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 117657945423896) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972369429) (lf 10403020812) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249001717) (lf 127557308317776) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 1008905279020490804) (lf 319523) (lf 319523)) (node (lf 499763) (lf 105563719991326) (lf 499763) (lf 499763)) (node (lf 12765570287955020955674) (lf 1071947981182058534) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 86321394720907) (lf 3490125) (lf 86321394720907) (lf 86321394720907)) (node (lf 11342766217) (lf 6641539514444890226704) (lf 11342766217) (lf 11342766217)) (node (lf 614467) (lf 109962706092076) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 8560262102494514708488) (lf 1925349) (lf 1925349))) (node (node (lf 792713258540826760) (lf 3359103) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 25841409253391) (lf 6715326495137909162008) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 900825483691229248) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 96767089967126) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 774708756708950046) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 8264916049926136627228) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 747682759824424974) (lf 134704738771141) (lf 134704738771141)) (node (lf 1908953) (lf 135256305746036) (lf 1908953) (lf 1908953)))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692598437) (lf 105564055633984) (lf 125905692598437) (lf 125905692598437)) (node (lf 1400987) (lf 774711499985092648) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 1044942876092203076) (lf 6241820749) (lf 6241820749))) (node (node (lf 25840603766799) (lf 3277145) (lf 25840603766799) (lf 25840603766799)) (node (lf 3020251147) (lf 6641602564839673528336) (lf 3020251147) (lf 3020251147)) (node (lf 1026937276696404100) (lf 864786791067549742) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315693605) (lf 7231862344203410636812) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944596496403) (lf 864770297789153296) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403384971431) (lf 7895981166252251250712) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712331) (lf 8265096218100487585864) (lf 1712331) (lf 1712331)) (node (lf 7852679219) (lf 107763145932836) (lf 7852679219) (lf 7852679219))) (node (node (lf 48929945329673) (lf 963857187447791646) (lf 48929945329673) (lf 48929945329673)) (node (lf 16443154597) (lf 7822239228152575868956) (lf 16443154597) (lf 16443154597)) (node (lf 12617996333166656897046) (lf 972862741596012564) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2105569) (lf 9076843009546522525732) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1335435) (lf 3260681) (lf 1335435) (lf 1335435)) (node (lf 1269907) (lf 864785697394393132) (lf 1269907) (lf 1269907)) (node (lf 16577388695) (lf 123155772080156) (lf 16577388695) (lf 16577388695)) (node (lf 48933972287513) (lf 13153894427) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 110512261243017) (lf 3522869) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875364007) (lf 1008922871206674499) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592303) (lf 11274911784) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 81372987424776) (lf 1826975) (lf 1826975))) (node (node (lf 10671480967) (lf 3260777) (lf 10671480967) (lf 10671480967)) (node (lf 90673421184014633310388236) (lf 8264961079325340647440) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933703852041) (lf 7822284277342989189172) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 7231862345302922264590) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108525703317) (lf 954846689523949592) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215841098488869093392) (lf 8265006119719660945432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206673) (lf 792718755695558664) (lf 15101206673) (lf 15101206673)) (node (lf 16443416757) (lf 129754184122416) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 11074084997) (lf 11074084997)) (node (lf 34636696838159) (lf 1008901984982138926) (lf 34636696838159) (lf 34636696838159)) (node (lf 1499289) (lf 7822230222052832739358) (lf 1499289) (lf 1499289)) (node (lf 14564368537) (lf 972867689868099620) (lf 14564368537) (lf 14564368537))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 57727112224777) (lf 7822104113566684741648) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 7822230229749414133804) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 6493992579054663139336) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10035389090457605750796) (lf 3277173) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8707709976289488486564) (lf 123154966773776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 105565330604086) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059530792) (lf 127553281785876) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 30238650343447) (lf 864776894858919964) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 8264852999531353325596) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 882790748511567884) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105591) (lf 140751448047696) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 9597689991) (lf 9597689991)) (node (lf 1368227) (lf 864791188510081078) (lf 1368227) (lf 1368227)) (node (lf 516123) (lf 954849988058906654) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 882802294390292528) (lf 1810587) (lf 1810587))) (node (node (lf 95117487743109) (lf 3375445) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318121808009) (lf 711647911062257680) (lf 97318121808009) (lf 97318121808009)) (node (lf 55530505183301) (lf 11543347244) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990887) (lf 6493893502061884063756) (lf 1990887) (lf 1990887))) (node (node (lf 936845489248256136) (lf 3506559) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 61027123585063) (lf 8264852997332330070040) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535388921869) (lf 954868679756578880) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429720636300764741676) (lf 135249997512726) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118208171532423) (lf 819744752982736926) (lf 118208171532423) (lf 118208171532423)) (node (lf 64324987297813) (lf 7084333436405832597532) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 972862741193359374) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753864851644) (lf 7969741127546529169444) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 79790579942186610048679940) (lf 3375405) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 1008911876090257472) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575901) (lf 7084333443002902364200) (lf 4362575901) (lf 4362575901)) (node (lf 1843421) (lf 972891879123910736) (lf 1843421) (lf 1843421))) (node (node (lf 9961376916589078724614) (lf 3473755) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 15772000427) (lf 7822194185559232315408) (lf 15772000427) (lf 15772000427)) (node (lf 1646727) (lf 105564793733166) (lf 1646727) (lf 1646727)) (node (lf 15906709733) (lf 7674638245168773726220) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 10939924496) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 8264925054926368129048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712271) (lf 1008922871206674508) (lf 1712271) (lf 1712271)) (node (lf 16443662515) (lf 129753378816036) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 10603749406) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 7822284264148849655836) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 1107970730417373204) (lf 14564384979) (lf 14564384979)) (node (lf 3162371) (lf 8560081975002093977638) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p33177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3528a9c115015122a64ac88a908c545460b281f30b7600dc0c5514f83ee16f4312512d84ae0ad4896514d8dfe02228a5c20d007a028a8a4c25f20ad17ae0ff80a68bcf179c32d85eaa28f20343c5488d8d0a08d2438c88d10e1451601b85bb02ca13a40e488c1107b254441e5143808e13d28a0c74d0ebd44fe1fc81aea11305940e4436986de4222195c6e1004502ee1b4832b01760c12213c67f2209108e211842708f144f62968748929b22c44a648c984be0aa2406c80d119144ee4618080a273007407640898e9e1d92043c0870002022289bc41d055142161009084a26b20d442d5133860611e2865c5570ea9230e86588c2a26308bc0d9512f805a4492841c727210544b61a882909247084417480a8866b248c43c4329866a0ca423c512b8dc61dca894c33701d1449e1a98290a24b135437c85b909d142fe29790bea24718bc890c5a90c15447e3be870d0dd144762dd84e8a2371c342eb90c0a233101c88349239162248c39c4ef98056009c77c511792420214410c905104144561038061014d444e396911180ca1432887c03b0286439a883c257220d44360f481e70026044c051510b90ea20be4a4882ea213004c00781e2a20f1c6c02e8292907f24cc41f454d85de153405451058b3e42b282bc07120ad440e0e9869d0c1544060cf86850bc907ae34b86be83cf07ac00c81e69d733a7c75c83df1d5143fe250868d213d43f60b481aaa1eb190487a4885926e22122e8c5d10cd943ee3a78772849f11ac2328699049d43e608c8022855712e425d82aaa1ef1b5436b8772a1eb1ff43604c1181923042879c8b1124509b612a8031063209b2878c169036143be05a8124a1db1a6c33650e7816a03a281ac21d206a19b2361c19721cd15d625985748d831b0c32c86c0a1d710344ae88a5929e2292874c70d09f21a142ef84c8a1cf1a1426450638976418a11cc21b04714396110821b01cd438e2d587829277254c49d50e184c20bf401150df80361ba286ec3750ee5436e37d827121b31e3486bc86b127f24cc49f50d588d611dc19e50d384be1cac37450d1a04a2062867c2d70e56018c15350cd8106219e43390cb92a6206a864c91d1123252444850c78e76431614890c3a04a2462446c9511119238e4a788e2a183151485fc04109ed42f6006886512a21ffa85dc255209a09c285cc49f098542de23f84c489cf135427350b5a16a42dc7c782af1ef942de15e82b71ee542d67ba8f9d05663e1a859c25504d942c626a86ef0a26139a857c82710d142b634b86baa1571bbc28b873c9ddf3bbc09c812b1e253bbe76e81331ddd42a63d287e0a14f05a40d640ef83a61a7412840eb81d6004407750a58b2604fa815c4b92055427e84f86aca147086425381bf04851e863d087950dd14286357909f898e427648789111175093610e824c8aeb0bec1d183828adf15bc3268574a13719c430d86a8a1331a0c3cd87e4a12f17e40dac81310b906be0d78013036902ae12e803f0e1e0fdc1718284815302ac00780a8a12b012c2794805801a20144015093817203a2848c6af211f1fbc846c957120d422e4858847929e211a841c25f08360b64154481f91ee207a832c7170e7d3d66378826c9e0f04dc02a805320ca3d642bf8f06a0cb04d409b805700a601448328f991e263e2c1b7841b20c14196832805700a6420c028825f0e620b4420d82a8a113097c39382d5054d421e1e98478a10b05a40f450838afe3c3a832c135026e014c832508184ba01340114941a0fa1cf2497c951125d20364068940a0ff378c336507da0ee246a83dc711009a13d283cc905119141de4a98866a0eb17b431250738c0a14c4286486f8b762e92408c81110dd02f611080bc86db0db41b38478a0e3031c0648bd891ef24cc47b50698afe15f41c1481790c61abc40b891290b341a442c506f8ece0e0a836c25f055541ae0b481e2a02b1a0480a506992b2241a833c1a5032e008a0c9c1930342008a11bc685046d41967cc857f1e21418e34f821d0246093a830c25f0e620aaa82fc48b09a5417646288279292209a827c21b209d416e463883b926620ea494c9491251227e40b889ea0b3254c46150578e620aa2004c00900021bd43af84e71252252446248eb92b223aa82ac835121122064aa888091e324444785045843a4112409c81311dd414e4788911114d414610d9044a09f122c11c504d9192241443648f59186254c47a504b9132253c42850458d0e4112824c73d208f230c4a9891aa08b126411c504385f60dfa820c42b207f11cc1c3503d84c2098c23c503b85f60d0a81cc2b31f05213e45a883592aa213a40ac815106940de139848f067940d60b8824ca0670f9445a889792aa225a818c5a70bf10f2e1e5902f85f6123c23c419d89220674264502d87821032815c21d03a20932814c70d09ed409e432902592a221c248ac961098622f640b88bc9003200448a86d2911724dc445488992b22222811c1690045408610e824ea03f16a42f2501d9166406e4ac885890c3257c488886092af25644ab5019891e0cfa80bc95712b222ca80ac4950471404e24f847f042e0e3426380c5117608ac265c81510a908de10d819f046d132610d823688ab132c22a84c88d67085c33a847f04511ac610c868d0942090a324c6b30c921ac2808c49d0991403e3aa84770cd9) (ReplayFast.packedGroup 6 0x18c4a74807900e040277bc0410e0613d24a5c1331ee90a568858d4102e23de4032911312963f8428687151ec601647b380a70152010401d81271fba3bdc0578f6b06c23db40808407105e0a527b6cff70a263fc27b5cff50a263fba7b4c35121893d9e032894b0a1a1b548858f79235a0ba46a080412236430405185d302ba21543ea87dc9ec73d9c7b48f631ed6010488d805b06c2029c7b682ad0dda0cd4148510b9ef201944a5910aa347122c264519f896a09228bec4b9049135061088d409e430f340b94d4182e2467c6a080651fc2253c4a591a51e42053c487d17d00b23df47b98f81121e3dd28becf691ec63dac8be8f649e43019401d91a29a83350479051a5842246928cbd19722dd279e07f89e7100d46b67bb85131ef9201e41788069ecf3da42898f66a34b3c348d091a4a35716ec596437186e2433a8d2d1a502e201944a7820b1eaa3dec02c8f7d1e663ddc7758f73117e059401784d5015e095c8cb4d419e120194889894f1e4e3c7420385f3087e35023a0c9190e7f1d04362873ea3531a6412551a780b6095c7998eeb1eaa059401780af100940a62ef9028a34b019428686d5008213d28d1c45101494686032894aa33f01944a58f790422442a820c4b72081467634f824aa337159427351998dfe1d228cbc7ff11812546786812d1dd505c60b8801300c208144a8429590ea0a5277dd0c322293bde77d85131ded463688a86ef006e246c82c84e882e301848c982ef02e144b602d83510e360a4288ac6ef0e753f86394850c82e301848c68207222a25440b881690a1a1b54394912d0d2e162c32e87d50d7d3c7e79185131e3d3f767f085131fb944b6323843d0f9e079c34f858b0cba44b28c9c205014d46360308f790a1a253c3948205014e0ba48858f751e1a3df47b98f8122fb016c487510b9efa14747bd41038522442c081516f8aca42c28adc70909e945160b48950a25b13d42f4510d81ae008a86dc6992041431e2b280330dde412485850c58202442c1484f598cc217924acc37112ab1cac1534953907600324a8c1e503d212e434f9020929f1cc4286494b8e4a14324a4c1f3228924de168917c9267019c886491784aa436a488c71b218d243e38d90c48a87150c8ad49058076464a481c05322dd240602b912c91ff09547ac4229842e08a2120c2190481091610c824484e30954138426b84aa09aa137c25504dd08ae10b822a845b085c1164225842e0892113c217044d138e26a84e289cb135427244eb89aa13aa121c21904850a5612b8294851b095c146429184ae0a42147c257051d22fe28b918c90c722fc4314857917e215a425c8bf109520de45f8836915b244445648e79222243a46bc91111cd22c648888d690932444424480f9162203a418c8b11061208e4588822901724144054829920a20a246ac93711a9233649b88cc90fb24dc43e4833926e20ca44cc94f113122ae4aa88aa9013255440448d192aa2342457c959115d22864ac88a0879324cc1e448fd9266252a46ec94911b920964a988248fff25443ff46d3922e1b4a32bc9030cad23ee47e865691f323fc32b48af91f2195a456c9010cad22ae47d865688c722bc2314895915a118a404c8ab08c50f2644a83c8801b20240064807900e00323ffc7ff0019202e405800c901f203c006488d843622322a6c2110a990aae12f82aaa19f097c867426d8dee09b2077c21d01dd41ce0379072a02b086c80a4173843e05ca182c26106090a9e12f82a6854b097c1524233843608ca11ac21b046908ee10d823a850f0974143428584ba0a12140c25d05010a0e12e82828547097c15143d584c60f5213fc25d04fd092e10e824a84a308741284249843a0922304c72d0c11420e03690828177098405d436980d20da2830c07120c146560e58022a3270ba48c8c14f0141253628b894ca31f0b5c82b42938e36095c8bf8292868f018c12f82d306de0a9a1a0c34108d20d1a88ec65d0b1523d689288f50c51251628b911c9007052449146d1923624644a989511006251400686d10f59463601b911ca18f0adc863518b8e3245fc88c51898a72180c88948558e12450a1e5c4b707950de60b781e886ef21542318911115d0aa616b806304be433c395837706f20aa28c3c3d70361461648486aaa307018c16b913685530aa420ac41508f1431615b825720ca0d4c86250c784ae0d4c86351818082151488a494d806e42ac823911c90831eb44a68840a2ff430c39e472f84be107439782a4a2fb097c15482a7082a0db289bc25f226d45ee48488e192aa238288ec4d50dde44728bcc2d120ad45de02b873d22ce45c22eec84f098117462ee85d089d31354274517584ae0a4a05dc753017545ce0948082a0af097c82b5171805207dc042512784ae449a477c5f50cae23bc4a788fca0af106c82b516f8e3644b28b6c0b90cd945ae37787170e7545a609a8082a26f1cbc89b50f3904643cc39d5167a1e6208a8b2c8c30109458e0b281f30391455e1059156a2c3434403f45cf8b9e19b22c3c5870cd9182603786090a19457e17687488017002c080515d809613d2848c68b2121249e4a98926a2b7010438190c10c7e029a3c5c6f90b7e1e2a415c951105524c64a48930a2830c4c37a856922814566438839e841b08348abc03d014d21e63b68879116224d28aac3130ad2)) (q (ReplayFast.packedGroup 6 0x40f4886435d8de200ac38d80531036206483b902511fe09bc481895122ea0f04240835706ba47c6454887f064147be014851920b9473638891cca3db0aec37d83df00fe219c13742e580920b9270bc6fd1c2d47ae34e9020a3d3057c075477f8efe0f52898c0432261479e388804d1fdd4796024870f07f60a12477c6890b4e23ba8f1c8ed0be9478602384f2a3bf1bc48b751dd8e22013427c4a8990422a228edc891073d47663788600a3af00b404251d58de21c5c4a0916ea2e7009c0299172a3a70b2c82b51d18c0a14ac4a751cf85ba0fdc14251cd809a13da879c0270e2e04dc300d0f3010517fe30085ff0cd9472e2949142a393176484a51c78dfa42cc8e2c30721cd470e381853f228540a60259028a38315c48dfc8d511f146f6187839ea3771bec8b74ff1859e3fc28c9c7032325161e2c18586a24f1c7c89342e585ca1c148dcc3f5050946de38f8900a36b1bf427351a58e3e009c09491a4a3371bf48cd51b38e4a1d228d8c169049946be38f8290a35b01c449b51a78e3e015c09891a586c2020c8688290a32f054c1de432f865e24dc36a828505060fac193836d08f21064151432f865e0fcc13f51938a5a13d28c8c731054d462e193847886730fcc19c518780c6029a824d04909cd444e02d9112a2df00c418790b2a22702bc0958f6891f7238c47d510b8e1e0a12864c39f21921cfa883c6590c1543b60e68172a18b01848c950c385ce00fc0318ff0a1831c141414f09856e3c2486190aaa16316a4876505d8b7613a27fbc2bd0a2e3fd219cc33904fd3fd637e90b3209a13a27f8c7270e0a3fbe46482a7050a0f2c1414fed83721ffa7f5c33105053fa6030820501413f9601f827e92a700dc26a816512a645427f1c06305a602827eed07704dd3dee032853b01493dae34f824c8a8f01042a380a48bb7176c0d84f5580721bc439d891b20ee42cc786c307221d3bee378873c9dd71c6c88a4e17807213a413785b5230d255638d8efa8bab106c83085d52291254638d82b90521252e40488a308190dee1bd872b20d9247e1bd89548bab0a5c09181e68b9f17542e7491d8eea44943d688fd118d027e04f8f0c8e970cb4059c7530165189e35688ab1211188e3a5876c8bbf0f4c871436786061ba20b8c6610cce162a0b1d0470e7d02de2ef84f8813f027c31340b3816e0c1204fcfe31ef20d9c09980b302e2143c297809f02c6166446e891d1eee1bbc39b871923063e0a0b1c52f0e62018c16b9149054e12dc1ff81330712097c70c8f7702c6188c82b9183055210e47aa8f830be6125c67283971add058e37783490a1e385c7c0838300761c5c18087370046246c48c816320b220ac41e88bf1e6645147aa80590202000c274861d1fb9027e0598171013e108e21f914886cf05c41b384228c4f05c4211c5391ef50d9e059806302e2143c7bc8f6b1dd6049c4a589511c3225642f8853b0a5e1cc48a48f8103de3df47bb82a707fe1c5c377834906ce1cdc48d8919123e416449788f7117e1db4799874d03fe3dfc7aa833700b23f9431385f301d63e0c11784229fcb164c377891b1232416441e90b109c600147eec60f03913bae7ba817101663dac7758fdd0166018c2f88f7902e2385e287852f1c2e3dda775ceeb1fc705c47eec53b1ef93bae0b880b300c63dac4ac8eeb00b2143c2978f811eee3d5438b86ef03fe3ccc45f8f6da08e1cda775cf7902e202cc7b5806312b2025404d806304be143c29787311f023ddc15387170dde0d2439b891b123241644158295117e04047758f33015a008c0c780e69ed70b4c7ba4f67896a134a059c0b31e19350637a80af00660c4c06a905d09cd188e654861716d902ce7b981710a7602cc0b886230a1e14e47b34623816605c42878f7900ca14bc85a860d1efa188c6a04f679fca3fcc3a0c2b70e813d8e2b190b0830f061c8584f4987ae114a059c1710a7602ca793c4d107793c9633f87dc9e4711a411c4f1f8dd61cda059cf7301663c32351c41703d102ce0b885391ef605c4032850f1ef21a8c059890512a23df470bceeb09cb0a542b28187918a23742cb40b382e208141058f7d00b6095c0f784d50a1e3de427280bf1eaa385c7998037117e16ec0b288c1118e1ffc41d88f70166061a272c50f1ef23d5477584e51e651a8e0b8852f1eed17c601d919089cb00dc057856509c9061e8a881870c521894241867504561a8c2f888af1099139626a81650b761ffc46084e48c47016438d87411fca3f8c37790ab23160a4c48f8feb11ee1eec7f485b90f7e3fb435386290386188a77dcefb225935063a08fe51a823f8a3a0c7412259350638d805b0dde42ac4a6829312320ffc812912d1eca42147a44c5b8a1e1cfa3a0d0250e812a26490873e82e33d8c0b8490f8dda1cf214ac03322dd06ee37c84e882e3468478682951a8205c47bc80651fc2243c05480a7024e0094020803b007a06ea4f3cfe50be63faa0ddd19d1eaa016478f8a8918b627ac0dd89e7015e3baa544c0591efa3dcc0dc81c11dd63ddc12b8a89015e465a78fc05913323dcc7758f81234e02bc1b0882d02013c763778910921f05c414a80651fc20ba44874f0986a20a4214ac2951e123d8c78e4f0982e20a54784910b1a823de43eb8f231e3e0194889871b0082446c79380a71e4a101c15686ed066a441a14ac2951ec7) (ReplayFast.packedGroup 6 0x7c4844531588d611dc1a18c7c996332c46db4e678442087498a4cb18a7e01042358477068621c4717874d1b8e088410e8e6719621bdc1368869125222448a0875f26364c7498a8ddaa63b0d54095839e99630104110821d1c7a15a46588c7706aa023c0928dd49ccf0104733930d1c79399e1568041057a0abc66f85691cee21e47274093812637ec0be8b7290e321c471748798e4e0a9a438c221043e420429f803f08d611dc1a1874d10e2399c6c88879232236ea43cc2b510f1399e1898e67261b15a466f4e67862636847338e4f054e1c9c73b82c118f9399e1a982b518e121c6024803f0442087c8408025055a09e47338313261a368409a82cb1c9e0d4c38f8057073e21c4148530d8626086c2b486f5228232c45e98cbd12560d4c83c84e709d606146f78d95059e146c6fc4e67855a1d3401f8d9110f20b2c6dd487986a61c7c02b8879052114fe990853e9c87020c8b391148a7f11ac23b83430a7e371c10f82212649371e721930d1b8d390e18783131c8515062a0835506a2395a2a0c66b0cca197c3348dd706a641fa29fc46b08ee0d0c7338dbd1c760c6410f8221263a159c2b48e611cbe008c12f86db1c9a13d42a0853f1b3e0bc41588a00a64f393c1a88ddaa643087c1109320a64b28ac0115323a1a2020a990c25d00454c7e25084c4a63b087c1108a2300454c6e98d85670ac636fa98dcdc10ad239c298cd319055e0aec6ce53199c720ad46cd5317a62e0af415b8e38a62f39041578e54a62b052c0925313843e088412f8022a62341dc48d8738a61f087c1108a1500454c361888db8a613097c10f822126120b046c8930b807e008a984c221043e1c5c12f80230442087c8408dbf007e01246c88db30a3646342df8dcb0e1e0b2c98253078bb615fc6d850a98d06124c85451e78e6201c48f3530587ee0a02981c0cf04554c0638487070bc14bfe24e8409098a229445b52fd84c2097c1be52fb8cea48c297cd05100864b1297bc1db03be008a97ac68b042e19d445552f386020e0a3cbc7970f461ba2978c39900ee0502977c4b90d3a078412652ed8972074412452eb8d3a074c12552e98d3a074c12652e78972077412452e58cea4b6a971c67525b6415435652e18cea4b6c82a86ae906f192409f883712254b7e1cc807b02814b7633386630c151166122832590b21ab218fc32508b20c7a96dc485018a08aa96cc6850fee1e6c96a52d7817e03c40ae52d589321f82969c6950c621aea968c5a70c261712967c75725331a1c94c52c58d0e4b12963c47d071a4b1a966c68703390e16329855d0b850e061c2846f07014b2e34d81cd0c6e182a964c38b258f0bd419051058c864412962c49909914b0e1c58882a5831d5c95d52bf8b6205ca95ec6430d794aee24687e2a47b19fc246923ca573099c1f046338d2a18cc95bc7fb0cfe1af295ac06905454ace25786930fdd4ac62ac80bca55f1c2c141512b8dbe44aa882c68122094ab618483e0a0d7106c036906aa0df03c483752ab915221fc18e52a98d02494a953c06d0545220e24083c104ce0f844418324a54b1c2c140462b8cfa18aa951c70f0e161f92950c3a709a54a7e44183e8a53b1e6c3f0529b891a1fe4913529989321f8a94bc7f70d79220e44c8882a51f220444b928ea52b126411b5293817e4142948c1750b854a3e190846107c94a363fb928b8f3a1f82944c707011104262ac8108a50f202c369528589461fb2941c68124fd4a06340864324ff1fdc922527d822a0df293dd2110bf149e624487f924b149d606f9274a4ef190c213527581b2008a084c109017949ce2a888aea4e315742e044f78e1213da937d053081949b624b87f70cfe1f82935c643249f1fdc92752698d024912933c8a510b949960348382a4bb125492e52638b5a05ca930c2b11ffd497e42b88e8a4bb1a04906525b8e160a12923c681248d49668288687066e1f8a912c4890746489292bc0e120a1102e145840aa4ab167c36052538b3e07aa928c7fd0c86493e33f9244a49b19fc914524b8c6642b2924c6810ffa491e32192458d2e1af2921c7fd24831a5c2cf867f0d7d484e1719212a47f01bc835523d8ffa1f8a91dc7fd09a548e63e787e0a46f1a648155235891a489a90dc4bb243548ce25787ed10c20912918c17b045148be1fe8473067d48b63b38cf501e215d2915c1a7099122b6456895ea4531a5431886bca44f0eac912c4b309a5488e34091a2a4431eac3f6521f8ffa486290ec3db115118ae34a862aa37f46fc2b55215a42a15b2116c4810cee033c0c2822ca43318e490c521b8222436a90cc67d0d7918ae31586bca42f04441c1521591aa214a909c03f014d4846478895ea41f1c3c140520d81c208e2905c5a90bca48262f092078096456a902c04904fd480e340904ea4031a0411c50a5819203dc1c78245214a20cc42f51ff896e10541c351fd8dfa45ba314c5bb0c5223dc01b88c720b9468629d91a0a27b1c0c89e45db80a604bc03f420382d2080c02185daa047019c81151fb82d60f521bdc06906f52256378802b1036206483b902511fe09bc4a8848105ea22528fcc02b026a43348ef4f07810a3c1c04348958e36015c4a89175078212941b2888b112947de3828748a2cb45948924945805245c44618944837716fc0dd491f80d2247a8fac71b0e7947ce02191310366))) (q (q (ReplayFast.packedGroup 6 0x88410f908105822a24013821f043a3c1c04181ef03ea015c70188711c712b1683e8ac4883b4c1c20e4b738582477c83b8b72929b0b046e68e4923f247540298e910b12379a20ec0871e0e04ec6e0404f9c3a10741608a89083a0b040b182c1005a1bbc26d88bf09d244942da8dc7026a3c1c04181ef009e015c10d8e59227e37ba027cdc71e0e07d40f7821f0442097c4a682cb1a82013c0114d41843608746a04dc7843636cc6e583f9035e07bc100808500aa36d24a6c21b043a3c1c0f781f5129a350683581af07f2384a4a6d0571bd110763778d910066107415682bd056e366c6ce894d117e44946ca91e51b55253689b8dad0e323db220ec94d0e2a1c5c38c871b1b5236b46ce841d226e41b41bd82cb0692364c6cd812b061e43224a6c0330dde087c10d873d129a246c6ca905920ee13a489291fd0b6a36ac6cd83f9009206ca5b9c91b0e7d2c063a790d295fb0acc71d41e5843e087430281e4958b1c6439e492d84f60cf23e8c7090a7a13d2195c21f04420caa3e5c46b0cbe1f2c3e887e0800f001c70e492587f21f9231ec4db0a1e18f485d84e68a7f04e42b28afc800f001c715417780aa07c403f4093815e04ac06a400788d611dc1a1853f000e05dc6cc809300823884189930c8bc7178c0478afd0272388a2f1c925008200fc01e85e304362f4c63b9317123e24b45b9817b02fa32f43cf8cd8925b02347778afc924b010401f803d0f96178e10d8bd308d6197c23a866907fa17a465e818519b1024e0128d91008200fc01e8dbf1b8e36e44928dc5012615f498d87cb1b6636fc32f86691b86178c2dd8cd8812736cc6dc8dbf08d6197c23a86691b960ff42f48092924b0af447f886d20f23d8c2be8dc082ef36dc003857d124a04d41898073000e14fc012846b08ee0d0c496856726363a0402682c11ef209548ef886510da20842c4815b1bba014c0bb85da925b04d4189807308d611dc1a1816115f905de012821b15fa2b144b785672636030c02587ff02ee37d231ec21b17a6197c334818502f633645b9863d0bc52496235865f0f9a1f923aec4e71186020a004c5691a81001e29f801508d611dc1a1866b0cca11c432f8669201e1d741bf8007055a002415d82c1124a11d43348db91b8a1c1439391371259249632f866b0a7e1994334900f08ee11c43ae837f000e0ab400482bb058224941c1846b068604d49948313022a2bf2497c92b20f2139a496c6e9260a1e0a492c01508ea19a4026892d1c81002600382ad08ee11c43ae837f0cbe19943358669201e14fc00a84750012249426d82cf057a369c496c7270e0644dc37487cd0f0524960048d91062611ac23b834308e21d741c18da10ad204549928afc801311dc238875d0706045429f803f1b8e01042358477068611c43ae837f000e38bc10d86650cd200241678dbf057a39dc8c190830a9a39f47048e750c1617cc5ea8cdb018e2c02004c47708e21d7429f803f1b8e00f4003837f069200942358343001236e42b48afd027241a47bc4009855a11ac32f84750cd20af400485691b8a36cc3e6854d1b9617941fe80938b7e0f7c65f40098dea1d3410d8bd30ebe2494495892d125e41e4408876d09d609c438a871d030a232420e8dfe800f11dc3ae83490a7e00942358343000e002404982cf06221bdc859886912524cac6d480411cf14cae16786f7062211dc238874d0ebe4c94020906926354c9623b84712649024e235847706860d2400484710706024c44993259b2204e48348da2912700fc70c40938dea009410d8311216621a4436892920f2224c6e48da90ad200f45e98c77012613aa449c6f509b61d34994875e8013009400488931b22010401f8dbf1b8e36e437a839f2166249e83b888e91270c4c1cf888f124e41dc8a0826d059f0b3c02680411b350b3e6d0803f1c7900266e48da90626010473c856918ee023c57e400788ee11c43ae837f07060d2429f8025000e371c99286f7216621a4448839f08ee11c4004400788ee11c43ae837f070614fc2358343000e002609d813520d23702003c0490442087c8408349004a08740038009059e4cb4189839f111e224c4938821228201fc6f981ef03e24c26704915588364422167c221043e4204041881b103a4164448839f062636fc6d986f523de06ec6e18dcb26121f2c6e240098692372473c83130ad231dc1678e8d0a364322003c221043e4204003932b2662021c40d881d20b2209444880091b92455473c400980aa00241cf83131b7e36cc37a91ef0e62139c6e1907326354cc602a8221043e420410e81ef266221c4004c74d1b6a3824189856900114cc602a91d31c214cae003932b26594cbe2bf8e82a65b36fc28a857f1b814cae189839f111e209406a93298afe4c6a992c0251b8e36e47228135073e223c4498927104a20848a08e3d009637b498a807f000e03542b3857f1ef14c5610f821d03de07c470188718836078a3aec8710eba3862658c68d08b11d7665888710eba0ab498c82bb057a0a9c3938da68ebb4c544388e2f0e9a371c37b826d10d224a43ae5315996214fc4388e2f1b8e00946dc8d910dee0aec8598865204a4c549928dbb00ae449a992cdb90dee009415d90b320ee246c432883d264a0b646e253258e2e1cec287851b0a4636fc6e1804b23a2253c8308db31b6a42262f683ff00aa) (ReplayFast.packedGroup 6 0xd446ea4aef8e9e1c8c3b94acd88e211dc1be866b0cca2b3437086e50ee6162a566ce231c3a25c409c847108ee0df42358ce9067a013c003821f04422bec566802315de4c5c595830f1c7a144c7204b2b95ea023c6384aef8cd619945774afb843e08840208022959b388c70e8971027211c423b837d08d633a419e804f000e19ac10f821b0cca08840118acd262e2bbe8a6858a959b025c566808f190125c623b846b19d20cf4711804f1c3a001c335821f0cca08846dd8db11b720abc2c58971004601046df8aef229a25546e249719c4611c423b837d1c3a36ec6d8813306a205744b84aef9b7e45342898dc4959b2cac56680cf15f5025e04b809115862bbc0678ae49b430c3c70c4d41861e38f2674c221043e0974985804e995b11dc2388221043a04942c4837e990f087c1108a0100452c1e19e8764948b087c110854f21021f4251dc7910fc128de37f874f21a611d433491490f62285e3c8878294271bfc23a86690e9e1ba43e687c10f0525be8de8e3c92db015c8b09126911f087c10d804907ea083c0d5404f809e166471447d1804e00b46df47bd961e2ca43dcc38d1605180e0dd912f1bed176e85780d48b3311ac32f855d8fa61f343f0454f8056009c6dc441d88ee11c43b9858106f909e63de87b90fc1013e13c857d000e09e43a7804f0a1e387423b821f08d611d4334822109ca1c24840833d083a36446cd8da3061e147409c8da50e5216247f0815b0c0625b437484f10f2a1e0a20ec46b08ee088410f804f09ca420419e82790a1e387410e8523058214847488e7f1b823be47bc8255061e477c2c48fe110ca21b40ad8ddd0c0a20844b78ad5015e014c7058fed0bb509e6027821f044209e420e908109cb139428d85211ce113966d185131b41107613c804f1c3a088410e841d1b2236a46cd8da3061e0af48ef813910d2224498e839f1b260d240b08124883b087c11085230582146c2908e911ce239fc6e08ef91d063de418791df10d221b44488821073e0d4c728825f23a2008c705804b02ee37d213cc04f0a1e3874003847708d609e419e84e50a46146c20e8dc31b7236fc0158709240e13c42bf8db30bae371c6d88dcb00a647b40f781f11b691076717857f0582157420e8e3f0a9e377a2aece3d0a9e376a20ec57f058211ac23a87090fa2012c27885d707fa10746f68dcf0a9f0c3c8ef89272639107623b84710afe0e0c09a80270582086c2a7830f1baa02bc029835517ce033c674855d02f610722aec0cf02f228dc51d88048a9f04d401382c10a9e209483b88711baa02bc029835501a2284c50b8cad02f220122a7c135004e206c4478177263a0e7c6e891d10a81139613c8e1d1b2236a46cd87170de20af498891de84f3013c70e847708e209e46c88da90afe364c1c1835509ca0ab415b91911b391396110821f04ba008c10d8c8717ce09d465a80cf1a0d09e6110821f2102097470e82c10a3636fc011857f009237cc09a80271cf211dc10d84710706376c057805306aa29146438be7148209e4676817902f6201420ec81b00fd013e2ae8d991c3a013c272854f083a088410f908104ba008c0248135058211dc238857f20d2166440c8821204a20f449088ef0a622c1c6f180531206395c398894f20e617b44a64b07a2d634041aa8dda929b378c6fd8e11120605940f88e5703920ffc83648ef9d1245ac73a48dd80a601546ef90731ba116660138f0722e6020c0f78ddf00aa07946e8455d8afa139220ecdc30442087c8408dbf005a1bbc20e454f89ca38746cc804f0a9e15748648e3e8abb11ac23b833d043614c46058cd7019e35d229ec53d0bae13c22a7cdc31b721bc4015841d9c3a0b042be8dc9160e1c5c093873b22ce1072272ce1d1b320b040278007042a3a442728dc31b82403c6dc86f10056107440d881d1042416446e89210e761c5c38c8dc9129a180c7f0852b0b1236fc2cc859702b613a4338855d11de2cf2272c221043e41f4003870b04ba366470e8e910582008c272874f0eca09d46a08af289cb088410f907d210238746cc8e91009e1ccc27290651cea153c2b28d74a0cb38746cc8e9120ca41f287ec1e51c111396110821f210239fc2728e70a0fb38746cc804f1c3241f4864c2c123f247540298e890b12377a832d07d0582087c110825d2102008c02484e51cf237cc83280271236248482c88211e0e05dc0f781e52191139601382c109ca246c4909059104243f414a8f0702ee07bc0f28e0a89cb45ac2728e82a1fb087c110825d2102008c0248df5052a37ca864c21f0442380c7059081052a382283ec0270582477c8fc91d510da014c02a88211e0e07bc0f28e110b12374220ec41d010607bc02a8db4a01f0b0410f822104ba1c2c84080231b7e00940248db3201e10740bb81ef1b6b07946da500f9036208482c8921037645ac88a8dcb1b921c6438d874f1b9a36ec3be90d29d2304ec09a8dc0960f15fc2988e1d08ee11ac23883831b8e2bb458385410e6241b41658435067a2c8c1c68afa9b8f04bc09a8db09a8316240ad4871857a477a027ce1d043e088402788711b2236848408d9b057a477c83b891b0442087c8408d9b057a1cfa438ce211c3a0b0410f821b044242044388db90de200ac39f891b124241dc410826f083a0f5c0f781f503ee36d46d98b73809643f2438cb73026a)) (q (ReplayFast.packedGroup 6 0x36743eb86d69b3b0ab4235865f0e160ccc9828f270fc11b5e156866b0cca366c6d08e1100e2366a153c7d71b3a0cdc15682a7001e3fb452280950dae366a6cec2ad054e003c7f68a45012a086c11080ed0dae1f5c6cd46d780d20562153ca45012a0ab4235865f054e1b5c7f68333008a4c143f084d1076a04540ac46d78fae0ab404a8d9b12b22914332866b1b42162a153c095055a1b5436b86ff0e16366c15387d5074a41f26cdcd9d1b36369a522d0c920d2403c0a982ad1c4e1c2c7f6833300921f5c156828107ae088410f9081148a38847148deb0572146c70d9137260a38d4718877503762036406878a9c4f389c83450c9a0d20ab40078fed1c4d42be6f082bf1ba941e670782bf1c0541a604a8d98a01f02546cc82ad1c4e1c2c199828108860ef2713c7d71c320afc7144d9d9b3a39541588e409b3b0ae415f8e389b3736741598d9a8c7b1c9c8cc45bf844208741b781248abb1c2c19d8282812b0ab433286690aba084410280650b7e44dc305894f04be087c1108095004516fe2cc85be8bd3050c0a480068b7f0ab431e90691c3200fc7f6455d8aba003c01d8007007a00fc02082ad201e197c23584750cd236dc70c8e211bd6388c83c85651c4e1f6c1fe85e90b7e38c2713c46b0cbe1f8471b8d870d4e1f3c713500f82aa403a83cc6650cbe1aee35f87d50d75419637f876495fb1bfc8d9496f8f3a0ff22aec2ad08d6197c8328afd00ca028483c896f0eca0e942ae82ad06560a9c8348e1892df087c110896ea0fb11ac32f87650e0e1f8283cc21f04421b9401150699c360acc7144afd80ca419415680a7262614ec98b8e6515fa3932832c2ad0e163fb4141833b00ca001a807c53501513fb619992ae9ed3230c8b84f078e1e473a748c8c106923a4277cd0290fc93a4681282909d13009c8b980af01fa2062733c47708d6086c11080e701d6011419f4e5d82a200ec0524e43843e088412f8071004538464ac858a9b731bf401c90cd216536861b78a369a5b0ac40414ce98e3e144c15990c68b7f0f7c2df8d2c81fb095c415902505220a3407e86cb038a1ffa643c2b10a421c6c8ec4c778d26091263ac6eb05721cea5e3c4e51c8639c2595ce6f056a3972583ce69056a395a57dd01d09892b3628d85231ce928de0389190941722d426049718a421bc415f90f2924f221445c463d9c3a38a415b8e1a8bc7178c72682c11ca9178e15a82b91cc914fe438841d924e0e7a04bc01b0e46284a047c35322b2449a027c0071c3a36dc09581351ba6017c6cc4007809e025c29a8006811300e437e85e323f9001e04b800708d611dc027863d007e0cf404780890a7e0ab470e84711b6e38bc20e857f0705107601f8e19061e399c6e9812b06aa2caa047c0070e0e1b5c36a846b08ee013c31e803f067a025c29f808f1c3a197c2d187e10ff636dc047897114160b5c20e4a0b88ee11c416b837e92e3399c3de812b1ba518f610f82210c7a25be36d80228c7b087c110863d0045224e02d8f688c7b001c23b846b04ba1b94583453f8a7e025c0278e1d08ee11ac238863d04ba097c19e93171402224c187896f1cce16041bf496f84be36ec23892fd1b620d445014893843626bc12e8db9019e282a31ec96f009e368431e80971c3a224c6db830f10e221a4448857d0afe38bc98e8dd292df013c6d0803f0c7a387415e8e188c7b38a429fc097009e001c37f854b2365061e3fc84d2812f013c0038971030e14fc04b8e8105b628da04bc04f12e2061c39580070c7a232404b870b007e10cc14240978a7e370470e8971030e18f448f8ddd0256013c12f8afb1ce2001c3a7865f08ee11ac10d8669067a33a47bc82bd190e31dc01e809718ea13743b28c790e0e17a231ec04f05ae25c229fc04f12e20b5c29f45e3a09a139a29fce1d0a7e001c4b8804f04be2bec0c38a371b6e04e423b821f08d60884011803f067a178c31e8295119620444388e188c7b00fc10d8aef1c22025c63a45e38a262bbc7088c7c8a7f001c4b8804f04be2bec0c38a371c3a36dc23b821f08d6088473b85650066008c01f803d067a39046fc830f0dfa18f42f18cd50a223a1a0c3c04f12e20b5c566804f12e2097c70e8477043e11ac10d8221030e14fc6e08e812322008c1a4803f067a3de415e8871178631dc43480c723b514fe027897104be087c110930b1c3a013c4b88acd030e097c57d847708d611c419e8da1004a00f48c8834907062f1c09c896f022a14fa4b7ce771c7a38444b7892710e12f1e6e28dbf0a262f1a708ce77057a38f26d0c21f0442008a0c3cda1030e33a26d0c03f2641061e12f8afb15de061c2898d419b8a0c3c720418784be2bec577821f0442008c012803d178e04e41878565030e39025e3c21b1b7237146e48db30dfa0af438b918d22d616ec48d8dc320ee14e41378185178d2b36027897108ee11c416d8727054e2324566838299d337041878f7895df35046df4acd8a7610fc8a94971809e3874003847708d611c4110821d19d20cf44b88acd15de0dfc0928da1055a4c5c37f8dc78e4a1d2629d87489b43049c6e38da11b6d371e595930e95df16244b84acd92e238742c48e1b06a638ba4b8c47719d2388c0278e1d000e11c41be8971159a15045778da91b6a21c443690791b8e0a549934dc780820cac87d4db59bc20d4472a4da99c72) (q (ReplayFast.packedGroup 6 0x20c043805503de1cbc8aa8de88e5f1d0498a46d7843a38f46f986f11cf21c5c39d89211042021c0bb81ef261110a602385e3008a010c04a8e2b085238f46f98ddb0de2014c041881b104241dc490826f0e760f7c38c87171cf639f436b8e788853011c2f180450086163403980951c56086c214815f01d60c1c3be881b104241dc49088ff22d644546f6871903761cba3bec08300a6374a214c21d11964164411891b0106021c88a805300aa07bc38c8dd11bce10a4884474182fe09ba397ce451c92391c36bc74f0efa1c1c86945e3812a086c093813b0262397c6ec85891cd21c5c88a891b20ee178c07542a5847e003c1528127027604c46568dd8854b013c11f8043001e03f404a82a50106021c02b805503de37bc70281e503ee394a152c04f047e01140218047002a03f404a882112420a9436b8057190d1b5e41089211036416404a8e2b1c9e107c6f7874f0e5206ec88a8e590e321c1c72d877d0dd10a9671e8eeb1c7108fe72180fd009e025410d822101da43941838127047e23fc43688210106015c70d423fa1ca049c7158221043603b419d83071c86025471d8e3900ae023c0418e451032409448182a481fb013c04a8e2b043608840008025005608fc721813b01da0c1c19d8e39011e03f43a082a58b120a92301ce3d1be61c2c19d83f5050d178e04a8e2b060e0cec47f8e3a847f086c110823e8b7f0cec7bc40fd8436088407e8e44854b086c11080fd1ba908fe012802b1c7603f619d80ec809f013c0038073012a01c403580fd05e208fc0ad8af2847f01cc003807101fa0bc4238806b08ee0df4028800f012a38ac2be854f047e395471c8e4d1b760a94727454f8a52456a11fc00700a208fc7348e8d1c8a372473c82a58a3647e211fc54f21aa001c028804f054a21dc4108083047e0d84638855d15de146c6a0455d9cca146c72f42a58e3e449c148827986c2376207ec00700d601c40378051009e025407e857d059e09e47348e5f1c9a37647328dbd0a36469213cc095054a09e46f18de11bae3c746ed427984f2206441090251242107c48191b71d19107e72a8e5722d6393a167c52920f50a9604a850f20f61f4411f82a50a362b347278e09111e240c6f98877104205da152c23f0fa237147078e551b6a39dc0578519059d08fe6f0851b1bb503f6003807100d601bc028800f009e08fc15280fd1bc214846ee40fd8a1e01cc04a8e2b083e148427285231c16370472884f71cfe009c05783510bb203f46fa881902ed107e6e28e0f1caa36d47408027015e147c167c0fd1d0e206444781771bf10a96035806f00e2014404a82a51b8a383c6f08e551b6a3a22152c06b0cd619942c5801b1c561d3c38587290dd201ac037807100a202541528dd71ba236c438d80270106206441090251242446439d8de70dda1df46f242a580e2025413c8819204a44b470d4279a2e636da11fc00700d601c4037801b012a38ac7268dd91cca36f47038e610e36009c29091a722e639a440d881910421d3c3949059204a248414a91191cbe39b488f890f1cd507b672883511bb9025671582ad03da025483485e3047e0a9c0388006847f08fc73282bf1c7508fe16082bb1c81025e287907a812b11ac32f8279047e0ab41538007001e1bfc14280951b320b3c73682b51cb6025c393843305490b3e20f80951b321c9c3918b070fa60b3a20fc23f055a0a9c003800f0dfe0a1404a8d990fa6025c21982a5160e0b3e3f38b2a854b11dc238806907060a92153c0450ab908fe04a823f0e4e0a9c84180951b2e199433487d70f82182c6d680951b4a17cc15687d31b5e199432f91990a660b3c6d142a7812a08fc39382ad0cca19a415390831c061f4c3eb87c10c1638fc72485f3233214cc71f8e4b0cca197c7bc82cf8d721a9c6c742a7855a0aec153841f0fa60b3a20fc47708e21cbc9329136859f0a9c7378e690fce39b2153c72704be284a11fd3191c9a38ec1588d9e83db166471582a7012a0ab410f821d0b7e09943858fed06660124982800f004a0a041eb823f0c060b3c6d38da51b2a36ac377851720ba16ec463883b11ee24fc8a8878b1b2e1dd46d6841f03c607b40f790748c0738a415c8e1a847f38ac2df870b055a0ccc14083d7260a0a9c7f6804d0092179c012800f008a09941c480950cca19a482b8da1226e182c36b8603047e37846ef8dcf1bca376c566880f225d180e7078e091bd2383470a8e130dde47bc2dd8775228d08fe029823f1d0e39d46e18df71d162b3409481f12276180a11fc23f0be63a3c73e8dff0dde47bc407d05b22a108fe10a821b043a203c12c825b144e27244fa8485047e4aaa407c80f1bfe207c6e6480f80a6179c10e88391bf237f46f98db3159a1c6489785b9123a135405788cb18ca07144074839903e37146e58dbf159a44bc3ba880c903f07d40298129015e254c73b8e7b159a453c40f80808daf1994334860b004a0b3c6d28d951b22365c6c98dad09aa45442dd8165015e01642f9883915321ffa2dfd069012a366c03882ad054e02546cd905720f21b5c720802b1d0e07d402a86650cd244dc747860b0b7e291440c80810a1e253a522c5f303ea0154156882b107a28dc8a4834906de0ffc857800b801607222dfc0951b361b5c10d81270b7e42bc0948dc5066e03aa36bc2bf1c310a9e5228095054e) (ReplayFast.packedGroup 6 0x16ac2f04dad917a13126d5c0451fd5289e2488a269b53071c34882429b4f11cc1a24da5892213226d1c69b0b15368617d833e9b3f03249784d9d8956429263ac71b1e110cbe165832e92071a14481418b806a062a07ec51901f9193638d8c74870b19341c24d9b857a47e24a2c5171289365e01c8ff69b2b1cc48d64d938a26431a4aac51312a9364602d91a49a831c34278472f896a1cba2f1c6890bc50d7637d835c8f730e543dc4cad8b624b2a0bbc02902ed00260958008990f1a4c9194c81892e4962632c48324612f1e15e91d4965700c48cd4b0780723fd2577c03720b91a8e0b786a2959b011c89443c984b60f2255ac48512d923be34988ee91bb12a446e459989261662238c06508e118f601c91b485ab0b5431e41e580de079254cc7252279298628c912e837700dc0dd4a45840241aa51ac4952419289e342922a8673011419c4a1380de4742503c2b7225927d625a90da9073122c11b44e58d3e20e222ec70b08b90fc61f884e4816f1c3405b49e98d0e4b524a7c071129d265e257901b12ae265a4e4c4b525d1265e34988ef04861e9c0db860a92db19ec98149538cf6177498149518cf613144279302929b41ec42a833c923b08e497c80e8921f132411c80b520cd240e153870b050a24060d2823a91df12bc3f648dd8d1e4882447c47d07361302437c67925b5157633d855c907312ec0918250903f1fd434586ac901f241c35647d18d1219d435641e183c245f23e5d09704851e2e24882368eff1a440e082428efb044c0ac47418c2e1922397c3b109a51b5e07882448cd71a7c334c1132041180e35685e9a11a1fb22f1c60f206116fe84e86ae8b331e743ef455d818e08aa2a1c06305a602922a0c03f05be3fb222ec04506760a1a208c7071601103e208845d081d062e2de83df031514f6021822f227244c2272c16b0efd11d602b895088e314d472e40b7809602da215c06305b6150a214c53b1ded0d761ef826e86571c2429e42a5a2fe0a420f6c6ef0a2e2442012c0251b320cac0f6805f0bd107b60f68e2b06ba0194287841f043e088400382a510aa390c0118e231c4211c423b837d0a22398c6ef8e5306a2290a1aec32b083e025410f822100ca0d740118e1d1ba611c412f92fd146a0d4470d435d883e087c110809d004611c412f92fd1406386c6e983511c390cae20f806521ca001a10ac6fd042907b604a835d00ca14e420f8e430442087c01180071c562154152832b0a1a18148c4847508e210ac2148007083e136c0a18e211c4608740f680990a2627a45308997037e38020f6c47108ee0df45038a030a2607b226dc211014510a63e58e28883f003c01d8006842b00e410a41ed83da39821aec0251b310a960a890e484f300e437e90b2847f01ac656421589ce413485940258b32009207ec1f710dd013e0278ab502fa2b1a027c18502fe2ac2012c073012a38ac23b821b08e2013c07e850f10aa1574714851b09ca2b3410a800f004a010c022857d1be638f473c857f07061bc46ed8053025e0d545f3823f00fe25b440d88191c9e41dc41e8731129e418413790730bda0ffc0bc81c91c1108fe0f781f121f9085604a8e2b0436088472190e501da393c0a3830706761c6c6ed8e3d120200ac81388fe81fb38a40278e2b0436088407e8215004a00b401580290c0603b415285be842b03f4027823f042a19a472180470afa39c210ac04f01fa08fc04a82151c86011c02180451ce2397c36b812f0afe376a10ac04f01fa08fc10a80951c56087c110827921020a947bc8e831cc2394437885e284f3393c21480571cbe376c097827901050a9638491ca84f3397c2a0841e842b38ac05f8095042a086c110800f00a201c403580ed21ca09e419d81270a9e38f40418e4f06ba376a11fc0fd009e0254715821b0442136c152823f001e014403582790afa43940768127060e0cec0418db91c7636a420f42799cc209e4728423f854a03f411f86698afa394402b8669012a15f42c482799bba04bc9918902847f0a9437784db01fa013c039809508ee11c41bf823f1c9a398473480570cd6010c0228df105e2251473185310afe09e4640466b812a087c10d822121ca008c076812704ba0c1c6dc8e3a847f10a42a0823f00a6107c332c12f0105107e40c8821204a24844a8841e847f375c11f85e380ae2442214c07301e232b411f8127028e1c5c7288057178d0a9607e804f1c86010c2f18e1d025e0a946fa857f1b9d0a9633281271c86011439880710dde025410d812f047e10a438b891b1242463483b88210b761cbc04280eb054a0c1c2bf88ff1ef119962c4857d1cc204bc6ee45e3809e390c02280430dde03f404a87410bc637d48b5857d1bf5178e04a8e43009e010c02286ef0e8203f4039821b0bc6206c40c905920ee409441e84e9117e19942c4857d1ef223fc18391e88cd315f4730466580e2390c02286ef0e5e010c23b821b08e219941c18a3720c210ec20d86691c763984731826f0a6206145a446698e620a9403884db22d623bc741894d0a6217b44a7466581e210a22f1ce430086011437787410e62020c043805303ee0a942c48429a2d608fa152c05311ba377211fc66b0cca197c334932f20fd03f6027809501fa08fc0238043008a0a942f184290b121b5c377873f0e83003c10e891b1242416483b882109d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a6c4594789888e110c2248271024e31ec3c4868709260f5c3ce89e90fca0a9c1de8f751f461f4c3df86fb1f3a3e943ba8787128620446088ead00561e7a3c4c12704e203aa363c78f0d8e1e2218ec47d063941ae27d85a2a0d3003c0d6505d802e003c074505b8d2612bc121504d89261e9434187e48a8700ec2a14c77895e31da818c4c5205f40747204ff7893a13026ddcbb900ee32aa668cdbb1ae131ee63d8ff719a1409e0e181bf18d5407e3b380f10701403e8a483809fef0e6464a418983121fba7fac30125613fae93384089fcf0a6c1c047f18f561fc27cbc76f0ee21ba277fc1dd03b2008a754ce6300da0df2202c4a90d2623bc20282429d0f32ac1cc8ce69cc73a1c1c14e5f90de307a66eceb51d560acc7544c1180ca398a5ebcc1117ae031c66e4e5d9cba397c09481311dfd30460628c109e5716c43364e398d3e38e2793c47d098d3c7642e8f09908e07ea3cfc2bf04dd069e3cf8685034d3ba603781e8996732cc7748cfc9def07ec777c175258939be34886131cdd069e0d38e8e9163217442381f8910f194c2b540b3816611e232ac32123e2221c32a88b10ae13ba61ca838f19a13a6e4ab88ee9bf337e4190406780ce078a747c62d203d3a2e34e82509cfb031c774463d8ac618f2726c69f2055385610b837684e3111c1384df799023e9a6dac6530b89368642784c4924b168c7df47cb8b4e1a443e543f985f60e8419f42718886049c138838907f224943ab8337077638541e58ede87f3123c96283f91d292d465cf8ef71805249613889250712110c24784490f3a10cc6fb8d70924b3a3c13847c38cf23a2a196c47f1d3619e46bf42718886123c1eb832d0d0e4b14513905107f224943f28fa30ec609c2196c32d0892110c3e18757004a0f2c4928e111c9924966d98d708f870cb417d84490886123c6da833f097612dc1fb87c316a239f23e1cda11ae10cb6221848f07ae370c4928763065a4b14513905107f209c47d1432d888611246e18e4d08663842138c307065a0cec7408f751f2e1bec01c827110d624fc3c3878f0eea16e47d287c31f3539360938c95173e300c6b18077018e3ab47768e6300763932492c48f1dde1a1c49292c49cfb1124221848f024e32545cf8c0300ee3ab478487e51ac61a0c0638d691dda05f4731803b1cfa3cda784c3f90f4a3cdc77bc17d1ad13bbe2218dc308663b7e7088d709d9b073c8ce4e839d063f9c9308ecc9d073a0c15c82bf1fb537de8318b51a1321f7c3f287f30cde115445988b5203620d46fb8b511d3711fc6bf82290aba05f45d64e958d0e414419b87e49d1f110c09383ba9d1b19e423f8e8b82fa08a2744c2a1070d3a1e3b888c906f90fbe23983ef067d370e6e18c95072633f26dac48f1b6a0cfc32f83f70fc93a0e75f82b31d853a0627c91dd008e0cf273fc48f04f6391a73ec01903591e8e24787a30ec61f7a73dc017054539e606382269cef198c73ac0db017939c608f919c8f2716bc3d78793079d39be2d387ca9c1b12bc3498e0d2565218625788609cdb093403390208347123c0d180e3046539ae0508e63007a08ca734c95711b939967c38f1106c23e82731c03b0141398608f82489cbf3a6c76f81371e55397674d8e95025a3b2272dc03b014539664ad88dc9caf1a4425788dd038e383272ac8a11099394e2a885709ca301840f4486185f60df482180f10ece218463b484591c22112727c0631191393600b80e690c321849594e4b9142210a724c61f03f9391e071833c9c8b184c8184e43836e0932720c693214538fe00782a29c7b12742624b51977e1a4c5a84e3b89261fcc9454e39823e4082718c47f183d38ae2ee82249bef2fe423f8df69c23384460f4e298d36253a713c75706410c0e18190ca9c43164496f4e15812a36dc5e580c71939384e6f7855c9c2311fc6aa8d87093a17742ae486f99ce21bc6c64e0f8d0611fc6bf855d10de33726d6c47f0ab9082602f806704250636104824c831336b44b04005831a00140c44e0d90c2090a705c8350736382645a84c69bc3098c6f04e07a56641bc63b4e0583a61392701c2ff08f137563498dd49bff073c8ca4dfd80be029240ac815110d047e08f90f888172284444828b081537ee31785a92201104e255824486c7087c1e6902e823b0d8c2308412822f047408b4df9910a214a205c40b08c20d8a6fbcbf90aba351a6facbe505162f2a6f9c775101937c60ca81a3004537be42784c683a307442724deda03a131a6f4d01d048935461ca8d12976b11cc234847706cd2d7e5da81c716bd045e08b80229727093481a81e88f072e4c6a881c118910f3e1e78782901b20340dd4a2994521ba26f3c2971955379642488ba9bc72ab43744de1879a008a63dc39d073631ea6efc301070d0d9e81e836708f12d465a890a3177d32ce1ca839b1965377602290c099e7127c6794ddb8472132402190e69bb33bbc7768f99025a3c42679c49d19e5375e1e784789bab03dc1224d7f982e15746bf4da79b4e0ff26e8c92910d1373e23c903d05fe1ba26dac48f1b69373657d90a29b9740742604dc9891e0fac8c54dc5808e13e26e1c39d072a32126e0c0f1036e09226dfc063054536f61dc8fa69b770e6c6734db5867e0fac23c4da1891e0e241ca8db31a2609cc6d04db3873a32aa6d8c3eb0689243e342890e9b5f) (ReplayFast.packedGroup 6 0x4baa88fc11325d9090625582190481446655a884f1e4d32163418c84a19b12e43355097842e061484b90729ecf3d9c69a505f93d24a2494c4feb8e0e1d927b3cf670916113409e8b3f0cd231bc9138219095e344c21c8d5507823fac07083b10466417c237833d0686012492d4feb99560f8c673848107160bd496792aa9ecf34d421c8f670cd2113460f8cab18de35547f5844f1771409e32f92c101293fae1e0817b1fd63a1c15888b09fd70f04241817b1c823a6c1f04e87895e06fc7434f67827a2cfa334c69f096a19a2743cfeb1c81090680d88a1115209041ab84089cbf0f0487e4b5f833e08ea3c1cb5f0f05219e04288672165019e707806696bf409c5af4e4784ea391a721c0e3033608ca3e0c7c12169383e00e8019024937563b187990fbd1036253840c9b6704841c047eba58a063c3f592ec9aa302cc1db4915922a2372556c69f1c8504f6138813d1a692406342849501c624023cfcc8121c9089625a8f6a827b08943cf813d1b66128c23d8aad092e431c6c684c1116622d480d883520e6307c34389e9253228ec3cc87610dd235448318c6f18ee03c43b88c810e620e026a8caad13d21e6494c87610d0e28ec37487851b66128c23d84c1116a238424b90c71b1a361c6a8843f0cee2ee40bf92d10a0a363a6e0c23b23ca0cf26ddc4ad1ba92ec60bd90cc827b35c409e8bb1044a12243cf90e518de431c21c8d8d1aaa113c5dc8dbb02fe22c25d8cc81044904f61128489183e120c6c3855d109a406c09e8f6718de12bc63782251baa4894689413d983e120c11284891b0e1574428884710a620cc426901b018e1e7c1c483a31a2612b46ea8c6f096a431c2278bb1177236ec0fc8dc102792dfe34e9120844b09c41128d3487c744646554225844a11ec251879f1d0e32ac6738267098222d441a8881112e2dfc4f492990f0a1d5c1f1846106392dfe6738c1f1cbe0314707879b16fe0c7a88cc26719cd42be90792a50fbd089613882251a6922c62548693037e22c4121486f84ce3dd2112c2250f3e3a1c6558d7119ce099c24084391aaa0f044f492990f0a1d5c1f1889b110a0c7c0648d86844b08943cf8e8704e2307c69a8d7119ce099c67380c504e234d4241848d218e3634437818510a621444428899063e0c6c3ab8461215d44561e08c7aa1ab1234863479f855a1e7a818c47b07c93346078904a8f3f089421e911921aa27a43c28499218e12fc1388d351aaa363423d911519a2447c637845107822ee43cf817f2061447e17d8499043612ec23c83f1258944561388d35078211ec4f487850946445288ec69b132d1fae97c81168e431c7c39087eaa23308944f48785087a43546a8cd51094609c469a8d5508f60f0488ac4c1116a225c77783e4a2170d2c2044ecd823e3b34011510982fe4b4287ec2f509022022872c48b1ecd43562268d70a0f3155c3b2504ba0d6368a818c85b112e0f9221ad2c525f206c21d6c6350b4502ce94c89e90932086c25a9051258a134c21a83f1074e0eb40594a3b892e28ea75cc49708f138460bd81ab1e6d31ee2418c7b20e535fe00f801b02491e0689a8c6487b3120c0bd904b18c90cb63c085b107a908966558e1107b2113487282711a6a0cb46b88c1f094611ec26288b5106a22cc4ab901b092e0e8417d855d08a2318463b92b301e21d9c1c082cb067a02fc1124c75895e40c25a8c3c107c50cb61388451092e1fcc86381af087a049c1d08d351afe3554254832d025e04cc60f8bb121aa3a7c2d182e308a22ec474f82ef092e0e8417d83f9067a1d843b18bd71d022d445d890d51e6a3cfc79c854900b631d479e4b5185360b5c37487911d710cb613881af065a2d4479b4d7f98de307c83c8d7ea1f7196488e50f987420a5c25b90428313128c0c450eb8a6a028a3f8c4a90fe21eac0e190eaa1e70f0497f50e5a0c6384286acbb11e75434e80d89571c0d42be3ef83e78f0a0f9a6bfc48320e635fa3f8c68f0fe138467088caa9c2711fc7094e119a2642bc21e83951c2143360bf8c16865b307c23f85dd065942be8578d70a193368463250c78d064a7263dc18518f542060e19080a18318b489043d987b2339a83ed07d11653bb63cd8e8e9dbf406c4ab8c77256603c486043d99956307c1ec8127018a10f40758eed07123b7a776ccd11dd943063b3838687b31fe41ec4bad81d63bb21ecc3d9091a32cc65542258aba08940bd8bac996712cc95043d987b2339a642c79b0fb92dfe3ab87dc87b309c469a90af1966307c24080c507b2321467e84a3098222d441a822502f611445bf43d9895a0bd40628481218208940bd83d9177222d44478451192943062568835116a223c6b84bb182f606145d8496d87820ddc4b650af889a32aa1ecc485042e20d44408809044a0f6418d50a5852e4102186c30d07c53c267848850a12f213442888a911324ab2184c3091151420625487ab21d62372424c8491139118e1848462a0ff0f4423c507da03631da83cd13518ed41d60eb869b224541ce2418679030a08a2703c4af1c0d36a62538da8a0df16a4881504b90a222641f0440d838e1a44206926704853a6e44c885c98f7412c1f240a1802600640504c1186860cfc022910a97af007c00a80e68f13124c945427184e2110c668878920a2049c5eb8eed088e0ef24a1c1311d591e7e7208bb88f1f)) (q (ReplayFast.packedGroup 6 0x1f0a9a7c835121245829a6c7f90b314d2e257877ea62f4c5c7c246a38d4611e28c1cef11f020c647e5492f8dea24ba7fdcf7923063fea9a4c67f03d54d1e2d3817d070a22ba9a2c7f51d594d0e6e5914ea6334c643b752078c3a481a9a0c68b265d08561888214a61b04449864837872a20da99fc7cf13d1057e04d815ea67b19d4997533ba29e407498f53398cea11fc93051f9a3f241ca99bc8d512194cd684e84c49fbf3f7c48453338c3a1aac82a87c2a66305fc433532f8d5641543b7532d84ce0f041ec532b8f3a1fe44f45321a4ae4c82994c0cf1dc5497e839925f0b894c9e30f807d03f94c9689a9072a6474bec79e53218eca4a6298dc84f04514c6682a8648a62f3af41588f94a62b164c35752898d164a22903c17d240d47ae3409296926b12d48f54831926a20c408053138d324c4634086bca51f1bdc947530f8cb2132239cc7170e7113ae01c84eaa61b12ec810530b84b2096c4045215818e4852984c85111c6170a243c48709a5322625184c48bd71bdc2f54419852a144c7b64415883210525e4c6d50dba1d925e2c17f02f62f225b1cc89178a05f45b1530780c6455a03fc12900fd4c1602981310a42020a981c6990d793c567cd8eb3025e3c5297fc48b121d02262b28088a53b1bd494e52fb9f5e3ce42dc8f429f5f16f42dd8faea17b059485e52df8c7e179a96ac03909d1477e33f91dea2cf0ae438d813b22cd4b3e10880a69e3f1bcc82c891b1e3d42ae1a98474a08f449482390aaa59714d40aa8da6a53b00cc94e51b9809246e2960c15501510cd619a8a0695132a2404352bb805a3d8a1fdc3fb08b9459e39d916724614abe02283312557051487352a1804e04dc041529d8ad2139a8ebc51b23ad1ce6375873892671bb439c42078a72181410389328de71bcc2dc856309c5477e24691dea51f0c44859528d80b60adc1a882a4a517018c01f82cd01494a263fa928485c31c14170833305011d7e3a683190ebd499e5818af3072e2ca2152c71b05493dce66e82bf05723dca120c4a108f60f042608241116549963fa881f213a38f2784c17d1e121f0a930c4a10d1a428292cc4930cfe4a3291dc699096a0932433c1bf1e3a428a275c6fd09d517ae18882bb10cd0186030803d0bd548ce4268228a2d3009c15a91689bbb0b846ee4d2d805634b2918c057056a020a6eec3311bb9457e2a5915e925f15a4019892f228148be6f786b298e331c494243e387c634d2915c07b174d48869108b310b1e2cda910c5950b2635d2907cbaf16f2033c5a950bb97662ee430d8ba68bd31a2c2f444eba17613aa47ac5b911e941a600c9068a41b326c5b6807915e5435e86b86c6a40f089c8fcd0550d5547c624687dea3db19c434492d122f61aaa253c1bf094e0c928f4c7f713d1477e3fd87e09b63123c2398db0a3b7319489a877ea1030f0484051d9891a48ea856c59b215941f683e8454a3ab1fe495d51d18f3a462286ac7f921a9473e33a8ad2a397120c11451c780d221e28dec4ad0c053fd645e84549d2b125c74a4e798cf639e24aac2b712a9375624b8dd48a87053c2a1435d806a0d72397c4890e5d1dbe24192fa88ef046c7fa43038ede0c0a235c477004a1d5c2358342912b0ae444a51b78072471a6f0c481251d252626a894892a712144a94b9b892237c46f083fc972f2e6c6ac861d172d2e6e310861b173546d62548ceea1db11fc876508f8d16423c356406f8c0a01ba64cd1b50c42187464c51b596ce186c5b251b3890a08aa8d6c8dd1885469655a8cc2a1db36841154191832243b27fdcec905623fea575c0f715d5453e250877ea00b128485b441381ee104a74bce5d025e04ac0998e969d2704ec09c8e9280df01bc2864f138d1a213441a901b1212091409986ae9d33368c2864abba29e2aea4a1c943200a3a6409d8f1289e731fc279519b8d1642828cac6d50a194646333865d0bc9462e2428228a313124c3f24c7198e2257a2f4c5e90d5d007600e801301d1460e15782bb1d89455612e91549f3b1a1c3f24ead89464242596cead1f3a0ae47c34951890a254255dcb2d157545fe6f884c8a2c31a2c357515988fe08aa8aac261067d454633986711abd340e33986711a05453e310861b157d451e30e8d72a27f1d5c01250ed8b6243b2599c6730ce22cca89ec6871bb544ee89d8b9b0c2e359a89dc61d0c1e2e7289cc6750ce619c46064c7f809a31fa1f7c48f07dd44c6242839712a5180e3458602a1db0f348765005928604bc0998eb099ef33dc5ef855d16090496008800f0249373e2478dce9fe702740af4fdf906a2ad2763c48f245d3b0638484f09b8b1c246e240079cce001a6d3c065007e029242cc8590485250e78889431f310c963468325048532be6578da705660afc7634da79d820ae47ef4caf9fe63b5c158900498ff123c023804b1b4d2b9628686df0b650e2e572838a98e70d541a88f9098e3239c357438b98e244c41c58c7298e332bc63f839916092b966388ae4a26f1a342508f718d5e21641224f5395f60912575c4ab19610e2e1c5838f15d5116634684a108b13b2e7b88ecb03e23d4a573c8e70c912b965728af5072e2b9a638c39b072a0e746384b2d8c3a2cb22fac6890be92b961c6839115c944c61c9838b15f1381e4ab901b05f60e9425b8e06a25f1a1451a512da0e644d46d451298226) (ReplayFast.packedGroup 6 0x28469f849f04e62c8407080d7199211f43fa868b2142427c2c78d431e2a4b12139cd49108602849ca8d3e827f02fc4218d55014234fc34682730aea2c841ca80f70826217c4198a6f027d15d60508d3f108635543fa80a11a7e210c6aa80e119923524139838d258a19cc23e80d724c243fc2c78f151a8509ce343849919ea210c6aa80a11a7e09cc3fa8d51164233244218d551a9219cc06b84c90d1a3af42c6858f1a8615d43568f159086355453884fb09fe354c833860f1a9d15d608a88431aaa1a340508d3f0942241c4898957117a1fbc793876707123fcc2ba4ebd908635546a4867301ae028469f847d0d1a128453886af226e49849a2891301e20e241cb8767117a0e04649829922fe4d7c68c4d51814234fc664847d1086355434684a107361fd426388bb11ce35242c986730d5d09ce4218d551a9219cc51a8b210b261a340508d3f0fea3ab435791370ece244c45e845501e20e241394ca18976408a421d2830f9e47a23a5c38d217103ce34a929681431fe486d80a11aa2312c24580f31aaa1a0490184c902ea4aa459086970d7a1afc306859b1a8601e40fe8ebd1086452c80d8957245a4172079c0a11aa2312c245868d0e963284483901b01e62c849138d4919ea19cc255824521220d848308f9481e73544625868d01421d2c65089072036049c257877f1aa603cc6a4474b8e962c84537c5931a911d2e6a88c4b0d1a02842458d490ce6163c6a1874b2036241c356861d218e353a3a5cd511896122c9138cf509561dfc27d8d5285e7185c35640a194de355492c87f313d21a1c2458a6f1aaa13241f88175240602fc3c292990eae086c68c80a109a611e4194838905e61d2c66483a70902324c1908267253d02865378d550fe627a43438d510966133496c9229089e11343e78d4f086a354c5ca92551c1e02843098f15164129be3f989e90f0a4a643ab868709164b148288175017e29bc590922724ae33d46648789089a3464649848104ce4a7c9644a6f94de436e2278b9494df354462592c502ea1a343f989e90f0a122c25790db1a9e18743388a6f14e614146a9500fa1aa353a6a8d00f0ff2418c09384b50916134c3cf8d509c17122c34092011c16132286dc7f3218d40ee34f90211cda243a80cc6892701403e3348b2099431924357861d1942353a75ac5b103b6182a73fc6170fa1394e33a881e9c1748ec9c489f49b3b11fc0628e0b2365328633a8bfb0932185c6a990db218d2e6e3fa935e94e74b449c6877e94df1fe424c868714e24e146a48cc90b26367406486ab19ea2434659883325e2324a418c7f5271d1e5e30785a70d5645ec2e2476d85f61db23bcc2fb26c20e943b6c37d20763ad419e411b85f6036c08d92b08eb320c43b645758712403a139ccf50aea34fc3fa82fb070612ec625838114e204cc1ce812b19262f1414d829917f61d6423d8d1904e640dc73f901901b61d843cb8b9a8eb31fd4349867309c34db435744df89ba353a07ac4af10b103ce34586731642164c357890911a2241c4ab901b0d4229cc5378ca118960864257824318ee4acc47780f301ea48b40dc80f10ece1c74664904b019213ec2a88d43115e15b42b884e109be1de43ac928699431a2c33985930d5e2424468883514e2087425a869d1ca62fec49a824d02323282729c0c718ca089c68c8d4f0d06413485887571ca5436e3fb90db1aa94e5e23f931b26ad2dce2f28b730bc137960fe8de509894e561ca8d550d161fd433985931feb3fd435750db8c4213ec6a150238d32436c811824ca727418c67a522d98ee36ec91692b29fd71a1c94c89e9270a3faa9c8c4a11e3b3c74121538f8946180a92fc679030a497a737c1c11cdd4e36471885ca7170ad4893475d805a145402b875ca71302d40219022a70f40842328238a70b125c51d8dd50fc61d8437453838e4646628c6c05b224d1e563ca84109fbb00d439d918d123605fc7ee52d58dfa16ec96a466580a619929bec1f126f91ca63a787290dd1009e029802700fd04c67de8f1902623aea9c0c6710d59439e246818690b31a3442c86aa828f051c873537f808e371427c870d0fc918f628a863ca5970cdc955489580ae22546964dfd829637f28f3c0410a5e13d2164c2c923cd2a2609d8a8892670b7c96547198e3224ca7b4cf6923dd083603182d304194df601580550109230e59588c3254134b602b8d2c854b0d8402d82a4a6f7053c491537985ae4b3a9bbc2e9258144360a88e5aa06b04ac29f4f1382da40d423284c899434be497b4bc5894211fc33a822b106a3c4c704422782fa089a29fc2bd061e14fa18fc267063d2dae06e910c96d32f145b14b6796ce2da4651861719412da630e8613194d2d9e5b38b6b0c1e2da289dc39719bd2e7e89d8b9e9d6b1c2c5804b9f9ad235b43098b9e965b2cb49bb8eb5056a3e3a9bbc2c1056e3aaa9bac39708a94dce1ce8454a6e30e6c793536fa6ca1aba9b6c913117a3222948d29125894dae08892ec91a7238c469536991664c7a7facff512254d9e33a881f26cb244c45e9356a6c7044425d936185f60e941c1535f88f613122dfc4c50ce616fa8c5c17d2315485e25d9216a6bb22f498f535b88b243fc1aa908ea6b31a74986535788fe3222639c0f118e54d563fc879ea6a73e4c7e983611e3131ce6398e64a62b1a2c98a5351890a))) (q (q (ReplayFast.packedGroup 6 0x1b9436d932081cf25fc072ce4901ca299c07280e7150127561e0903081cf2b140738f7f0936097c5068389072a290c25d89d5152a27f43399137203e4242512d0391f25283650689fd13aa2a543398a6a941b039c7bf80e5024e12ec5068fa71bee0ee2506c0e71efe28945064d9788fe12843469339098e04b46f440e793a22b1409380e501ce27545408d7f8cea11fc4c44ac59c922b12674c67317af11f44c440e581ca3dfc2598a431d2e03947bf8127096635fc37286e10ee6097c4fe80f71e1e3c5c1a984cd1cc92b1637286e10db61b9c6f140e5958a2f5c0d983a7024e005400f80e5091a12cc81e8db71d261fe48134bd789660e8c9004ac59d2e27f474b8a43024e35fc07b89d117ae3b740638a94953b386c6e983611c5d2a3623f922e94d71a347fa4a678fe604f4532c7f515012626251898894ab120c2ae49898fea466a073c015003e039c4c44a51a49615fc9754a4d870e0ee24c4c26104ba0e245268989092e0cf2526c26104ba123419e81b2944b3dfc25a87f3144a2a041ca868b13aa3dfc25c8a710d5e244c45e9010944b19cc54a4a0d8976290a4efc47b108527562c98a94813f1b9437090dd08ca098412e8a25013e0d140a984650f9243ec3f244cf84be09747c88f8105663f1204fc9df075e133c3f98389013e16342cf815524ae273450289d5135e4ce4506409f93be0cdc51283a5075e1b9437090dd099e495c3ed809e948f0814108860a813f1b6c0ac91e7097a10fc0ac817121f6097c00a801b0042097405385390a7613ec2f0809f035a10cc4c68f351e823cfc7718f3b19d23ce2518c47f0cf608a24efc4b9066e28941d78a3102aa277a518d19d0dc2006c0108159146207a404d850c9463005400d81d309f6029a512c3af0292277e50789cd84be09743e98cdc934744fc8aa497584be09841c4865f24fa26224b4c8b32036255c4f6496788a20ab412f80150036008412e801f144a268c07284470356277c3e487bf0fa6273417880a30a1e259c7a18f3f1e663d1477186fb158a46ea4b3cee10736259c4ba817b12d1277e0108015035609747c28fa71e8e3fcc77a49a3944a0054010825d003e111c0d589a31f0a3e9c7a38ee1061e03b477a49a3944a111c3e489cd087a268a4e6cfa3144a008400a81ab1e6e26342da825d1eea0ab41ef90d706b916f67ba8fa31f4a3e6c79b86fb0eea16f41ef90d906b9268e4ef81b31c92273432f89db1346131445a89d1134e2964517c8350edd28962238a2f0d0a289451e49df893a127c4ef89db146128f637286db09321d943f24a2f804210d2512c0210f3610d250dc30f1b2d286634690a293f30e3426049f188fe368474649ed98ee407c95949df894212744ef49db84be098425d924c939b11ec23e8a189347295453589a313f211ec63a49c58d161fba4cec61d270126364c68f8f133926368648f5114a1262e343823493132a047a7897e8cbf290c203ca2b071a2a020d9c4430cbe12d40d989fc87cb3ca479684071e1506ce0d9865f0966262450a844f096212cc5188a2f131606fc1f2885b20b50f9625884b314620f04240889707ca05d40bd92c5136526264c488350cbe12c44e2844f1c9220d401090d5086a263452a89cd20e62a724c6c8350432197c24d8a1b131a397c528498d8ce228944c6918b136927160108a4721aa113c5339073086a26e24c4c65f096229c432f849b10b6113c0108e41131a262486a899d086a2892209c68d082525b60df8f6086130ddc11641b38f0a1fe44f48015003e197c23287e101da19bc86a84b3096212d424d8a1b004200540d9830913b6291c52689b5019e46cc426901b089e39044c6430989020c244f689f113be27644d5822d07820bd470a43098902086418489c5147a299c54682f512d90c2610c848104ba0c245188a6513720bd411680cf030a213490e8ee486130864240825d078228944d98a3920e60614067884d1dca0c247734a258782086424082f521fa22a442d884d20e6113c72089829437197c25884b51432275c50d8a25136241cc426901b1c82113c4c4465f84c2098c24684790cbe00943ab91d49c3338641888e1ca4ab0054010820b03554936088837ca45b144c824520184c2098c2449155227e11e287ac5a724bd3a5e10e84b51d2d3e3e4c6818513053df634b921e9ee7168487a4f5182f6271266ecf7319ba3e3c1588f7c9e9f0e6c5154f4d9e9e3d442dc8f4c881b1eac20651d98f5640b28bdc0a305e1436e3fb9240a19305f40bf89b4a13b1a440e093909c93493c320801b0dc218c4286407980f23922811c7f724991ae634b859b0d713fce1878ee0941720245054f9f890643227bfc26304c2086c24c84789dc328644c4817b13613a7607b907c9d2f123481e431386263dfc1878f9e86270c641898f749d27280406289ae9cbb397474b8e931d3a04d4770438387062c041be49f584e22cba00bc017001e039a351c4b50d3239b491d89f5043a123491e91d901761a8a57dcafb04853c5633d80c721d93af633d817d044e1374429885111aa238c329c56d0ca6170a6f6c49f071a44626a8c4a1072a37b42094a6fa13a4d7a050c0a120a1210e339859324c115d60e08617064909ce089919c827f12ec0888248814304fc6259393014234fc1398395071a2c840708cc884e7210c6aa8d490ce6) (ReplayFast.packedGroup 6 0xabc4dc928f04f23f34183847513063f1a23ac2af0e36146c23a90251355260e8a68fd31306276e28c89ae9373015c432886d204a208489386651fa614544dac57d1f7926c62bf8f19055e470c77989b1136715f47e949b18e3e444a4d7c7d71f8116062c08f1893571bc448c873a85df3f341779382934f0abc4c98ebb0e3e049c09981391e323bcc01d82051f62268e7aa8fc705de3dea102c065085214bc7e380a30de22444102805d1ebd264e09d89839a5a43442de45d58e2e097c09d85210c021cec02a89211ebe20849c480871e8a07bc0fb85d50c0a3f024b7c2ad05be0b3419d8fa51f26443c8c68f188be33f042f88fb0917f018c01f832e8be3143c29a8fbd0be23e4c38d82b31f0615040558fcd1e3e3f5a2f8c0650dde0ab41b88fd30e2e106439b8ef3123617c482c88bf12db082c7a2496983ee07d47a293891ebd259624c8f9c92c700b428c91649113004c00781e88def00fc8c345678ace1bdc1368dd10ebd21ae10f927508d51e3625b83a525fa1e323e2ceff09c91e3625b82fb06fa0a7424b878d24ea087c83f478d892e12dc17d846b0ef3421c3bc472188fe427a37dc47f116622d480d88350d6207cc1144373894a0dca379ce190049197e23d933a844f19e411346098a221bca2edc05722d116f602b938a89e71a0c77644cf8d3a3ad2248c2d7260d102e2378bb4880f02845fd4403890a425a200ce6d17250476252811c878f12546e043738722102a1accec109e50d5e248917e862f11ec879431581923882189c499218d0c2e3cd8dfa84a712849b84167a66a1ab2072c4971346098413181031d71034e232866a816325a498f407f98ee0d5495940318dca1b8408190dd07663f5401887d3099d00c6073810307663f5404f807f1d6e053c77881551f7202c40a48f17015e09747c080310626016c1ac83171c5a0e24072849b08ca094c131835706161f6c7e88365062a101c26388a9116a100c3bb83db106a21a4435886d104e24fc069878d0cf208a40ba816707fa258c405436580621002185c25d230628aa058c6e50db60d9203fc3b31faa09747c0835901ce040c04f831301ca119437286db002a007c15883c7080e02fc82880e702060ecc189825d1f023f5404f80b105620d5c18b8e2d093601fa058c25d1f0200ac08183b306260ac47ea835901ce027c07286e50db63c5c0a681451f723bc418580b106cb159c32f430b81ce040c78b814520a20dcc18b888907663f5404f8e2d0712006c24d8365146601fe03f82f1115102c618580b10803176c859407f82060ecc1898fd5062e2224073809f0712126c232846108ae131c45a883500fe3c5c1b28373148501fe12e8f8105620ecc7ea835901ce039437286db002a007c03f83c79de2054c7dc876501da3f2c34392c50fca02dc7d685630eb901fe1d98fd504ba3e041ac80bf20a201fa1acc6f70df610047e5435786160d5c50083a9142901fe057825d1f0200ac158805b07663f54129840310ca21ac4368359127e20847e2807f12ca27443ff8e8d0f8a0f0c1e3878d1fa1100e136826f1f960f6c200c7db1fa10d6638d805b10ca21b4812882122ea45cc20184010a1e3f4c3048f5c862f039c1d98fd5013e006c1c4849b11660d6412e8f8100361b9436d85bd143e0c5c32fc7651f9516f61d9838908a90d662638a8086271b94370825f21ba3e42178c47d08fe26c2081c96f12da126c232801b0766039c37286e10206276c3b98313042e101c23f84c5116a16f41ac82f114050d667d0825f1f0e12e424d83591cca20241238f57080229c22dec22309361194130825d0cbe0cf405f8a3c880f006c540431393a2039c37286db0d0e495c3b284cc820725bc4b6801b01ce0c4c08182f1140900864de8a4b002a0084708899285e3097c12e87d30f921f543df84470b7a0bc40f1925482070ecc189840704be3e1c4b6849b01ce039422a88b312ae260c4ec81150e423c4402d81029307392418983b308aa22d441a88b312ae406c4b7840712da039c12f825d0f921f543df85bd03c605d44c186b313da28fa203c34906260ecc37286e104be1dcc639907d13f90c4e24d846500360ecc073826104ba0c4c2039257067a02fc51e8a80862725b400d83b301ce097c18989e31466281425b811514ba0e043b38e0d037e11444c9431392da0ecc073831324ae259c507431392da126c232801b0766039c37286db04be098412e898308fe1314459901b12ae269c05f833d0eca197c18989ed13ad269e24d83b3134d260e24d825f135e26cc4d584b7022a26e41c08767256638344b081bf117a260c262844508f626d251ec9d1134f2a5433d90ec92df11944b6896f131b1144507496fa18e25fc1d980150042098c12e81ad1e8e25bc4c6496d8766097c12e84b10f833e547c282af1f4d13363e487e48963097c12e87d32169078e34392571479006e3fc848d07660984131801b1c6e11e200dc0e7246a12c474b83b3003600844fe8a4314e213341458a0f0896269c0f1896c899b0ecc12f8f948767039c37286e104be09743f98a59150248d452183b309621dcc538844d141e0a2c7c887e71f2613343e043b394b22a0424687f301ce0984131847909a6409c1d98a0e94b31fcc07386e50dc21b6c3738a592482378a52cc4bf14c928368398e8d14b211244d3497f81ce)) (q (ReplayFast.packedGroup 6 0x3f040808ebb0a4605dc0148f83009a3c1c1648fd71f261bb415c91768053009c7e380d11f4a05dc7e081011d76148c7a286f1057e00a48bb8f928053009c7e381011d760afc37880d11f4a05dc7a28fc103ee148c014917905a23d7c1098b65146e0154294836f026218020bbc71b0e2e3e4c7e9807102930b444ac410181a23e941748fc102023e0c7a280271f8e03447d2804103da14bc0bb8065014a053c77981491e3202bc05386f1006a09548628f5f02ca016413582b31f260dc4714894f02e2291a135ca09087e20148a4891b23ea3e4a0f6c04101a23e940138fc70a1e14747de817780ca05540474133855a4b3a068c0d1026604047c140d182663e0c0688f19004e3f1c7a28e351d7600a40bb81ed0a1e148c8e68fc10ba617342c341ed8afe3aec7c980571f8e0b047de813b0106206481290ab06c905de0138fc7058204cc7c181771042248462d907a82ef009c7e381331f063d140bb82cf1f7905de160813b02ee474c7af413381a23c640138fc71e8a00d403786f1057a3e4c0998ebb04d63f340f6891b20ee21c447f835d1de60c1c7eb80471b8a051c3ca8fbd040b17547e941ed9d763f1c15e81ed0b120812135cebb00de3e4c7e382bd006a4a3c43690771042246c0f68efb26fa1c5c7af8fd308360dea0f6c52102c104ce7e382bd026641dc48d826b1f9a3f1c2c481ec84d71c248f34133857a21c447f8f0d1de5034609980d10a5e3aea068c1330a1e03447c1806f1f26009c7e382bd1e8a00d4029812f0cca366c135881b10423bcc7e69077124237141ae8fd70f2a08167e987171df504ce0688f8300de3e4c0138fc71e8a00d4099834906aa3f4c1028fcd219e3aec097826b804e3f1c0688f83057a3d1401a928f10da20840378f930cca05dc2918f5f14263f02102c0d11f0601bc7c980271f8e3d1401a813306aa3f4c3958349057a1c2442a8ef3025621c4436882109ea003c020906d1d7605dc20d8f5e82670af481a8ef310aa3f34947831110d241dc448891b073e04cc7de857d03db1ce47e940d19e8a034401481ec81a303440f6cebb02031c448f340d18e2201340138fc71e8a04bc06881f11ebe474c7c98a0710ee2084918850f09e90346160907b0a1e017e2948a891f79009e7a2805f1e320abc7d280271f2601bc102402788523aec0978053232607b40238f831de60aec18780af004e04041a482d9146d009e0578029105a20bc4129077103a0344135817b004d0b6e21f80a6855f0bac54c405f80d6017c102cf8303db01348c9405f80be05862bf8fbc810f1f347eb405f935e3d1402f8f93010e0da47d2852d02c23aec16d80410149058615d813b0a3e0b6457640878a5a0da40f68fc11f4a021c75d82db022a471a043c1270b1a00d403982bb0a3e07dc0b0808710aa206c7e69077251d07b62c6842b02c2011c8c9405f80de3e9402f8ebb056214b42c4857f1fa63ef40f681451de6159c7e682eb15f907b60378fa5015a3f1c17580ad1f8e14b40568fc700de3e9402f8ebb056207b43818aed026e450c77941ed8a3e26ba02fc05f02920bb42a340ad83da3bcc1028ebb00be01bc7d28145008e02b2102c1ed1de601bc7d28145016a2b347e68047056600ac290864d123641dc8e288fe83db03c40378e3303da3aec02b8521026e25c444a41ff83fe3d120f6c04100de3e940a4805f015b14bc047c2e9014901be23a8ebb00de3ec42148fc7015a3c642c48fd306a6023c09381430a7e3bca047c06f1f6211d475d80ad1e3216247e9808f1f7a10a47e380410a5e019426d82050a3a3f02056c4751d7601bc7d884291f8e023c7de852f055e0d445039035026621d4779889110aa0e7c1888fcc811f11d475d806f1f6210a47e3871b0de20abc2bf83351e3101be03781ed1f7901be0568f1906ca02b478c84751d760abc38f806f01123bcc01d8143134501be17780ad1e3211d475d82af0a1e144c2888fc71f821c940378f5f00ba023c183830f221e3bca177c0ad1e3211d475d82af024e07b47de81391de600ec8db80ad1e32219481282ef06cb16247e942ef83da3ef40568f1908ea3aec157871f06a6269c893828f0a2201741ff8fc1040e3d7a0f6c0ad02a315fc78c40ad807211d475d8065055e0d4402d83651de600ec056812702663ef429a857d1fa61c7c893887310ea41dc498928f04f23f3418381511f8e136c0f68fc082a31bfc3118764815b0d4415780ad1f7a25547e3815105de107413c42ef88ea3aec29d831105dd054623a8ebb0a760194392805b01e20abc7e98e990aae023c183831120ca3f32056c4751d760d94779803b00b60abc2be81511fa61c7c893887320ee09e418380e9015a224a1b2c05b0dfa0abc18791fd025602bc4328365204a159489389aa88eb00ac3628fb10eba14547de857f08ea3c623aec9e31f8e1b147d886fd0056015c15784751e3215fc7de813b13261d746dc8fd30ac60c1c8a68fcc88eb04bc23a49e38d8a3ec437e802b00ae146c4dcc91122ce26ae4da8fd28d8b015c15786c51f8e1c6c4d59127140e3f4c4d8c5891e3126ae0158873204a41dc4d58871251e143c4c1cef310aa3f32362c02b00ae0abc296898313623c641a886651036206483b9025251e0a447e686c510aa45bc77949b18afe16247de89931fa5260e3eb8fc10a3e26c47de447586a2) (q (ReplayFast.packedGroup 6 0x9c7d8804d1f060b947a28f6922e21be440c8fd7204a0fdc2de82e11f4901360158f931fa626bc02b80271f6201bc37e8fa51ed20bac7a2804d1f7a019c7798d9102a1019e19b8043232e054c1db81470966377c074404d935e00ac7c98057004e3ec437e8f691e8a01bc7d282eb0e3e00b446191a71de63c6419b8145009a3a441db405f804e3ec42738aef0ac615947a28fcd07f63bca028cf931fa64d4c8d7404d804e3ec40158f9300de3e9402b802d118618f47798fcd008645349658fd3234e3c62015c2d900ce3e0c02f804d1d7600ac7a2908300a21f5c3e68f5f118e3f047eb81651076062a033c067009a3aec71a80851f4a04d40978ef31e3201140348ff0810b019c0268ebb06d2377478c81291de5019e02f804d1d76009c7d8802b1e8a00dc0338f1900a60214465882313b60202033c57f00cd021602680511d75019e0268fbd00ce3ef475d813b02620da47d24067809a3aec8418f5f00aa009c7d8851500be00ac7a280370102206c82c81bb010d017e0268ebb00563d140f890831ebd01360138fb100563d1401b87271c6a430c7278f83009a3bcc02f8f19015e019c7de8565025a02147d283711fa6024c06a83191f9a14ec16a40938aca1bf44148827125623143af8b2b1f9a143c16a40859e323bcc7de80271f6215941c4830f0126057441388c5165615342888fc080cf009c7d880370a9646647e685690632019c7d28093105224ac2be91411fa5019e2a5843f2581017e0268ef300c621e43938e4f00563d141b48fa502c2009c7d88139234214ec8a99075022a017c1088fc080bf14448d5404d8076018c3938e4f0a760b6a01ac3711fa500ae02685ed0056468475d402b805600d4299804d0bda253a026c04d00be3aec2a5849080bf009c7d890831ebe014446388f70fae1f347e08fd70a3207d42dc862480a3009c7d887d70f9a3f045308fd6809b013475d853b092101361728f83006b3ef40138fb10a2a00e48418f5f0fa61f5c7ec87cd1f821a9c7eb81f511e900a617682e71f4a01bc7c14027804e3aec214852f00523f1a015c2e51f05009e013802b1f8e012c8c9402b806a00ac7c94035806a208449082b90052143c01380b71fae1bb48fa40358052143c03980351f0634b42948fbd015a04c201ac0290a1e009c38891b905ba3e942ed8ef304ba009c1fa845d1f9a1bac014850f0e2246e416e8fa5251a3c6415c91dd0bb23f044b4805e805701c4014850f1c6a14a47de80351fa61c5c0268fa505923e0c15f802b1df6248441093051e320dbc1688a36809b00a42948fbd006a14ac7e087310a1e0e241608a8904be009c02581f51ebe05a4522841b00460aac836811725e500d601a82ad058225647d24035805214a47de852b1f821cc4287802702923e9454481f51ebe291420d858505560dec8104029806a009c8148fd70dda01347c191cd0052176416e82e305963f047d28ebb1f26148c02b91f5122224647e99025140e26c2026c02700ce3e4c8e4804d05ae3aec01582d11f4a01440138e351f8202147af805503ea366c2f58982810b097c0258169148a0804036841b03d2008c34e90950ab21742033c051009a00d401390291fae1bb4719871b00de3e941748ebb0056015c04b8fc123ea0a4c48d8919124241dc812882111fe09bc148808507b60f7425282f503ea252a028c04d004e019c7c9806f1f4a0ba40284067804e0b5c028cebb0a46019a026c0d11f26013475d80270846472401a8fc100a2415c7af40d1809a3aec0158035004e40a47eb86ed00ae03440f7820f1f82148c88b91f481a301bc7d2804d1d76015c0158035004e40a47eb86ed0e66025c7e0852323ea0a4c48d83ff0fb241dc2688f4904dd025e8e4802680cf47247e040518a4607d45b2404d804e011e0329156806b009c15680291f060afc1598ebb09223e4a014c7112371009e0688fa5004e3f1c0bb80d11f4a38d401a8f9300520b247c1402981a23e9401a8f9305a200a40268ebb004e3f1c15f8046809b01042a28211230d011e01480470f9e3f5a023c0d11f4a00d47c982d100523d141ae8865107a011c0268ebb0082019a026c50f05a245e48a4894f21123d7a023cf4506ba41dc48d80271df63f1a01ac0271f8e3d1412b804d1f060acc04b80351d76015c02880471de604047eb835d10da208495081eda2e605447de41018f9e00a2028c04d1f06009c7e382b3012e1bc47a280511fae25041ae405180521c342eb84f8806b3d1401a802901a23e94020854522360ba440182112302029c9bd8a091fae3c647af80511de60d7405790bc812f01347c1802901a23e9404b8ebb00820ba403340978a1e009c7e382b30512015c2908fbd0202011c2be8ef303da21948128097052107b60148f4506ba09b47eb832b1f99040601480d11f4a38d42a78fcd02020c1c18c8ef32286054c36a91e120ba424c2e985ff0a1904060138fc705663d1401a828911fe219481282910afa025e2bf9352809b025c02640678a1e084403280a6809b00a40138fc7009a0ae475d854520f501360688fa5009a1c4416e82831c6a0a146e48dab1de63c1c7eb8029004e3f1c7a280671d76151464d40678dda015c017873d0526246449083ff204a20841488085010645cc1a481ef03e2049c78c8f5f048e019a014c0d11f4a009c7e38f451c6a) (ReplayFast.packedGroup 6 0x3f02028c74f0e0e00240138fb1000a3f1c6c98ef3066e1d92026c0271f6215047c18009005600147e386ef0e2e1cec48d905900223ef46c98ef30076053c7aa8f19054a3e4c29c8fe31f822bbc4b640118a6a00aa004c0091f9a00440288eba802301347c982ad000a3f1c71a82c1057e3e940088f8280a300ac0028fc7004e01447c182bd00d23e92028c0091f9a01347c98063055a38d4385803f0e623fba026c0051f8e0ae415982b71d763e0c2a08fa480130ab40028fc7004e3ec40288fa505820adc15e8ebb1f263e0c0268ef3001224bc78c891f1fa501360558fd7005600147e380271f6238d419c82a91fa61c5c29a8539009a3ef2028c02b004e00147e380511f260ae475d80698a7217c2028c02b004e3ec40028fc70dde014402d8f83057e3aec2f88063042224142a48ef308323ef2028c2ad004e3ec40028fc70dde38d403889591fa61c5c19780451de63db494e402b804e3ec40028fc70dde38d40158ebb00a20ab416082b9057e3e947c98f8300b601a47de80111f9a1cdc48d9059253a3bcc022833102a6417419740118e160ccc7f682810022003c1f983eb126e0db436e8305082a0a8a034c0051f8e0b047d2805b057e3e0c15c8f93055a009c7d886ef1c6a365419c84191de501460028fc70e7e009c7d8802b1d7600b40028fc70dde246c49090591042021c77980511f7a3d8c9828fcd1e3216247e9871700863e948b385d51f25010e0138fb1000a3f1c3778055255e4b2c8eb8f8300863f747a2405180563aec48c902500d23e9402a857f0afa01441688c9a80d32484410802700d23ec2043c0051f8e009c7d8802b1d76246c82c892110420a540f6406180c21cf2034c02b1d7600b4332815080c300147e387171365015602b80551f2645e47af405b800a05dc7e3402b80563e4c03180051f8e016c7d2806100d2021615e8133007e3e0a034c02b1f2601a48a48a37010a3e0c01f928b0dee04543c6843104fd0216030802b1f26018c02d8fa5010a3bcc01d9378810b00147e380271f622f1c04489aa80c30184034c02b05ae3e4a033c0050e7e3f1a030c05b1f4a3f0402e802b1f26253c2f68e2900c6097c0138fb1000a3f1c3778e35229228dc1ff84b7014e02940eb9075086204547af860b1e3201642d8894900463d148f9847680bb00147e380271f6200ec01e803f1de63d147c185bb1435016e0158f93129e17b43988e2900c6097c0138fb1000a3f1c37782d30a860d1c8a48a371e320ffc23b80471f82016c7a2918f1ebe01644a4405b807a0184011816d0c15011e1698a3706921cc41a38f19129e08343028f451ebe059402c85431de602bc0138fb10066135471a88bf12463e0c0938255100d00ae0028fc7004e3ec438d802b1f0600fc02382ad056e3e9405585411fae3f340328933014e3ef4108804d9e3e3f02023c02b1f0601347e685411f4a00fc0028fc70e36009c7d8805b1e3201740238dfd1de6364c7de405b804e3ec40028fc70dde255402d8fbd122226ca02ec06500563e0c0268fcd0a823e9401f80051f8e1c6c0138fb10dde16247e9891122d60d4c02e891b12323d7c82c902512de0a3c77983ff1b26081c7de8fc102962bbc0ff80a2809b00ac7c180051f8e1c6c0138fb10dde1cec48d9059253a3bcc1718047800a3f1c0138fb11b4e11c40a781431f7a3e944aa8f18805700147e382b3008e246c015404780ca01bc7d280271f6200147e382b320b2011c48c9025009a3ef414a8ef30076053c047404d851215f42bf8f1900b60142023c0051f8e00ae0138eeb1f6100a63718764800b001475d802900563d1402380050a763aea015c02b009a3e0c0138fb10fae3f0496a88c7127e16ec3e68fd707be1b1a026c0051d7600a43828dc6805700a42878725005647dc7c1402b8052001475d80271f621f5c7e085111f7a11c4779850f0e4a46647e6856900563e4c03783191f4a05548af8f7b0e0200f47eb92fb1e8a0f7c2754029800a3aec01580291f2500160138fb113b600ac7c98057004e3ec401689af000a01347a281f700ce3e0c03482b51f4a1f346ee8fd71de61f4c37c81bb0c523f6446586a710463ef404081290b0101a60138fb100563e4c4d7804d1e8a07dc02b8963010d019e02b86fd05623da2026c005135e00ac7c980271f620b947c1806f05623e9417587cd1fae01342dc8fcd160e1d3c1839064809b01bc7d282b1004e3ec437e860d00ae00b471a8fd70b7229844b18b071182232c0f781f5060e0c64812882310223d7c7798d2d04de05a4021812707ae06ac0d883b7045e08c41a4837506d6178414684790b560ffc8fd4005804e3ec40028fcd0dea019c0268fa480cf26bc0158f9300ae009c7d882b500de3da47c182e51e8901367e980051f9a1d340138fb10dea00ac7c9871f135e015c016825709aa38cc02682e51f060ac43e68fd70b7229844b18b071182232c0fa90251002204414891750eee09bc1af90fd114640b2026c02b1f2626bc0138fb1000a3f3437a8f4523de015c7b482b11f063774779802d03ee232c411808102523c6409b8160800b26bc306802b1f26015c0138fb1005a013415682b1056a3e0c7d282e5054e0b841998f451de60f5c1fb85bb03ee3f5c2f381bb118e232c41d8823000a0204062812716ea11041de404d9fa626bc0158f9300ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c47685f684171a6434086be840f02fc827420589aa135c6d6867b242907fe34984af0efe184c0eb40518cfe01420f6c4d90f5617f20f1c21909b2135c32b88630485075e42e881302ed06ee1ca8e12836722d498f41ab954a067c4e94193813605620c5c60d09aa13642e1817502fa4b144e5417789b207042fb416d80ee07f20b1c5c70c96172a0b0c06304a1057625182f508fa282a058c297016101fe80d895700fd054e09b905514a905466328e552059005628286850436141c85885570ab200520a7c4d709b222aa0a5c0a31e4602f20a4c18f0145051e6f7822a8287086c789866c82770e5485041378ce64c5209ac499227904ce3ab87f3253104c622190d5035d04be4fa8d28825b053c18080bc8253125411c411f88da40fa08bd25717924a62081c7ab10610406321930281db03b40808b49030a2e92080c17b02fe301a076cbeb170605f469340e987be37ca01ac7070ea2014a00ac015006900b600a802c81cf005481d40e5802a21aa06ac0150f89034600a9388815f005439440ad802a4e12055c0151fd5029e00a8ca0814b005470540a3802a2daa04fc01525fd027600a8356812f00546f84093802a3bfa047c0151d99022600a8dfe810f00547384085802a1faa041c0151f2d01be00a8e6080d3005471c4067802a047a031c015022d018600a890e80bf005497b405d802a064a02dc01520cd015e00a927480ab00543d04053802a1ba2011c0150045007e119823508ca19641264015802a014c258801e80a7007c00a825f04ba0ecc3e0403183e607dc753402188f6262200fc01f002a00c200fc015003e00845078015076603944b34021931a097400a80e5143e1bcc081903d092625d4010404d8cfa494a018c1031efd007e07281b28037428c80e9010802b0ecc12f805d1f2a38dc00d804d01ce0e244bf8055207a126c0188015022612ec78d8a8113a20d8402b83af14050056073838900b638dc81e803112fe09747c286e50dc21b6c00a86e7003e1d940768fcf0fc63bd4337867f00a60c642b38a2905e249844eb405580ba25fc12e8f850036013407383890dca1b6c00a801f08ca125c335876501da3f3c77a8a0f06320ea402a8a2280bb006c02e4055950201544e8911914550176026805d00be1f244b2405f809a017c1c48a8105e22a044e884a3098e22d441a8a2b156a2a5202fc05d01ce1b94370825f04c2098c12e809f074a0ebc75c849714060d140a287731539017607386e50db61d9402dc3af141d0136156804d00ba134402d87bf000a0e245408455116622d445d901b106a239c72486e50dc21b6c37389fd1bc627443588a0d0d66394c2f98aa302ea13cc553405d81ce1f240f1405b81ce418c335809f0769013602682ad04be097402e805b1f09017637086db0e91016e7e482b31f29015e50a91191471015624f84a113b1014e50f89bd019e29da028c6412159013612f825d139a4c5a023c4bb1d71010e13b83f8806b1e840164033853236ca016c68520ce3a3a015c7f71e49009e212842108f100460b280590ffd002602c80af100d00160138fb1000a3f1c004850f0a26146c28b8fbd1d763f04008802b1f4a011c4998a24805700440028fc7004e3ec4004851b1d76019428b8fc10a1e0212008c0051f8e009c7d880090a363aec2898fbd0afa3f4c03285171f82143c377821126ee44347d28ef324263e0c8b7830f10d2224498e815080130014013801100563ef40198fa51f623aec01680091f8e016c02a80351236248482c882125760a540418fcd1de6010c098402b8012009c7d880051f8e1bbc015882112420182015c0111d76002401580051f8e009c7d885310afe13ec27f8fc11e32014c4a291d71e8a07bc0fa91451ebd00e600e84348067009c7d880111d7600b40048035124220843328f190afe00240088ebb004e3ec40168035124220843328f19123641640198f93000a3f1c3778fbd052a16241028ef2806f4c3c12640358012019a019c0271f62004475d802d000a3f1c377805713710046015804d00663f3401a8fa500223e4c0378f83000a3f1c38d8009004e3ec46c989551de63c6419d910e806700147e380111f261c6c01a8fa5001200ac0138fb10dde1cec946891b1e32416429a8fbd1ec600044888364802300d47d28009005600147e380271f6238d403180110e2a14d429c8fbd1f8201740198fcd0ac608547c182cd1fde1c3c7eb81630c1100ce0028fc70056004429a8fbd0a723f0438b8fd30012009c7d8873f1236416414a8ef300663e0c01c91251fae1e442084033859a0a9a008c02b0a72009c7d88009000a3f1c01986ef0e7600447de8d931de641242b18fcd1236416427485b520ee00ac71a8fc1208e2bbc7eb8f4500be3e0c13c826f060e0f5c29e820b04f20c1c38387310076385c00e816b013a452451b84b70f220d9a019c02b004e3ec401980391de63e0c16682a71f9a00dc2b1804d8a6a3ef201bc009004e3ec40028fc70dde00e47c182cd0e76246c82c80371e8a47947eb802b09c616e403440358012009c7d880051f8e1bbc0268fcd00223ef42b18035245a364c01b80391de63d147c1833105be0fd47f24035800a3f1c38d8717006a3e4a026c04d1fa626d42a08f83009a3f4c1b88f93000a3f1c38d80271f6200e4004802b00a23f5c82380698a72) (ReplayFast.packedGroup 6 0x1fd454141b589aa136426b8671031505ae33885c311c22424356409f813e26a20a5c11709721a14124902103b2198c051814b03d9045e08592e6813f08140e0809f135a070c4dd84b9155902ee26c84d70d5a02ec483845b115d027e0da8205022e07040e1809f04ae06dc0b589f304aa29a20b5c16b0fe60c4a0b5c6890382070c112816b0ce62a5a112ca27036e2774524822522f9095e0db89e514be095625c8f6a844b1264106c06b00c105ae23d80bb89b2135c0b3845f0c4d027e0db81c1013e467c4ff409f836e01ac04f822513e502ce87284b50916086c94c80b30f3e02ec1db847902d6018a102c1b513a6136434485f711e6212c77b41b5822e01444e781b5153d07b602d888c80df05d40d2819703f606dc03741b580a207b44fd81b521aa29fa0f6c051144e295c0f68a6d093212e407341ed8d1e12a43d581c303da0f0493740b789321a1c9bf898b009602dc27c870912c907fe3e787d50fc1045e08b817780a22aba08bc177022e19c434785b50bda1b3c26a84d90d961b2436684d704aa081410688df0b8617040bf81f10c4e1f9c3c3893d127624a448d875b03fe095c28787370a5614bc2968ed684af014432382571db63b647f0800f09ed095e0329195217d07fe02884d503fe191c8058ecf00ca3f820ffc4d50d961b24287873703fe3b3c29d900883ff135429c85371da105de338868f09aa135c0bb81ff04d615aa0ffc59303fe045e2da85ed00a2135471281171c3d07fe338868f03fe135426c84d704aa237c48385c10f0a189c40f87f313d2095a0bbc1770b261d5c33881ff09aa136413789071212244c12a88e1117a117c22d85c10f0a075c4b2825684df19c440f90190fe64a6412b41778ce21a3c26a84d702ee09b605f856d04d723448c2417784d605dc82889be84d719c4347826389b2135c3fa84a30c4e116c0b342038b8605d44c541d78fea13120bbc6710d1e05dc35586710d1e135426c8907121223ac47085f50bee170c3d581b702ea05fc00f89bb085a26da0bbc1ff20a226b208bc52b0c8d0296145840e80a3045c0eb84d509b2080c34780a5042e19e412a88df02ee01443088263040a170c0db87ab030a48ec4f0842d13b90146347814f11da045c0eb805113d648ec0db826303da184c5319237133105de101868f03ae029433c8217029e216c08b8051095e1dfc0bb89991b5210dc5314177814a12bc101868f03ae19e410b814f10b61dfc12a88df0446045c26a84d90c22098c2e181c7089e09aa052c0a504061a3c136811703ae16d402884d509b2135c91e87571d8205dc3088a851c3e46fa0bbc11723be1e1491e87570d1e075c26a84d909ae170446f88e511d6095446a85f7043215ac0db923b13dd0296101868f04de045c0eb866f0cee1a5c35e89c3014a27bc25781770c86266a101c11703ae408c13b89cb040609e433b8a9084f3408c08b80a513ee086490180bf04da135426c84d711f223542b68a9084ef408c0eb867904da045c26a84d909ae48f48ef92590eae1e1452981850b92239446a856b152109be3fe811684db045c3fe858d269109ae08b81d7130a26440c2842d131d045e08b8a8284ab136426b868f115d081626c820483af075c08b825514f64b644df425583ae1ff412a8699014a48644e3425584d6075c101805109b209544f589f3135a289c41c89dd0872261c4f08619038612a48ec90530bed09563fe82550c8649a40eb8f7d138d0956257826b03ae080c3fe869702ee267c136898482ef408c02881c10486217440981770c1a4c4412a426d8c724c42135c7fd03ae408c4e58a9b0d0218e49224203a0461a3c34989cb014a27da0ebc1d724a209aa0ebc26b204601447be8a9b150e267c10181d70d4627ca0ebc68f095e075c3bf426b842e408c08b84d909ae29ec53e868f14f219ec47c88d50c72135426b87f7190a1b043ab858d0ad5098e347820c84c315b446985c284731a5411c425f8ffa4c4212ec69523d5095e4b589bf0cd226b2106c4d9041909564e586191381078e0f1820b8be623ba08bc117152d080e101861f0c322a6a101c99f0c22268208bc7f70406045c36042038b3e0144545820b1302080c96c89d2814f125480a80db0992038c053420b84161a6408b82398cfe4a5a105c20b154a08e4340811724fd08e633b805109b2135c54589ff13a6187c10c8693135222bc42690730892296a105c11700a2135426c84d7154a27fc33b82190d2622bc42688df0b821e1410589d320e62ad452d8a2d06b23eaa105c4d50cee136426b8219115e237c9484205829e478a101c5910409050e34086990c72190c8f49051258a4be43fb9259040606c410591a90af2050a108c1b704e5045e3218639022e183402884d50fee08444e989e91a823eca0c5c8fb0b85045e0c587f3047218e4321860d0cfe4964108898113a627fc4f49299022e1a6421a8791006a050a108c9a904222a9211cc18b0fe618e4321860d047208143f9933f13a508e6028858d0b2227ac4cc8a87041608444e0418b8d26062c31c860d047209520c5c2190c1a136426b8677115e237c3218631135206d40c542558c86267a11cc1b50c622a6a11ac7570f0a25920dac69102ee06d48a74233831e023a118c4d909ae1a3c45688dc842b11fc2ee8c648423135426c820f8cf205f49848e8c841b)) (q (ReplayFast.packedGroup 6 0x12ec17d849723a2375c3b1876100a612ec17d812309ca020c744829685a31d8c3b08052859f363c59e828f059e1a1c7cc90510b46036c16884ff01390b3e59e82cf19023a543f9879d05a235b46878e9d18d50b461688d6e859f363c10e83bb1ade1fd416784b9085e414474a83290f360b4e1e8843485a31fd4251828f1a661a2c23d90a10ce63612167cb3d1ade354c80888bb11ce04dc6c242c1983a0b0463642cd859a3392053c0a71add08966888393195100de25d82fb092a0af401b822500c6022473b9020806f072c0c78036859b0e6c6b742cb9a220e546b7425f8c86097a164c48304550b066cb8bc4857b125472142bb857603240638bd48577336c0628c0e814f0e7465440518d02029a008c051002100260288008801b014400642b580a21b4a158c05110150abe0288804855b014436842ab818e164430f8ebc8553190435c40e7892a039a153c5591ce90a961cd8bd6852f0d8c1e581e8851f164c6c241399a661dbc60e412b978a365c0958139226d0a161cc886e820319fc3fb81008507477c3e7926884ef036c119426d90b6217440488a5221509ae3fb814382864c4a0c6c699096a1a8c0c692b6846305bc03681e8840b12bc10c901b12ae101445441e38ff648920dac0bf21d905de24b84f11d821c343ef416b892e42620a7c60d052501460b5844f02d643540da84d909ae05dc028868b03c619d410b8627133e053c30d84fb1331078e0bb80510cea136426b81b5042e1a2c31386210c3a05ac0f184d909ae05dc02881b50d1619d410b862702d613ec86a814e83c74354543416b82ee1a2c0da80510cea136426b92f51212085c313816b03c6265473f862104d9078e0bb81b500a2136426b92f5116a4d5a0b5c20503c627fc0bb80510cea06d4345847f02d5078e0bb868b036a014433a84d909ae4bd448486af0b1a085c313860d10b6256c4f292b303c631dc82d88ef0ece29f407881b70f4e0a4a102c231219a2a0c0bb868b036a014433a84d909ae4bd448486af040a215c45a8276846309ac0bb868b036a014433a84d909ae4bd448486af040a215c45a823104ef11fc2519159098e04e44c0423182ee1a2c0da80510cea136426b92f512121abc10b8a5f12ee08c42ca826d94fa13ec53a426b82ee1a2c0da80510cea136426b92f512121abc2c6820510ae256c34f8273022619ac24d87ef0ece162c2ac8089011a1df405f80df22b246cc51041b5836a215c102c05102ee19d410b84d909ae1a2c32b41b5840a4354552805120e608140bb8675042e135426c84d70d1622bc4678a5b269a1d5c54b856b0d4e06d4227817d13510816102817684c70f4c50b42578f661ebc029422f82ea13ca106c5a9223908263fc8f6683771d8c3f24071893e06ea028c05100e22aba05dc22f034a083405d42078d3a017c128407180e2274a04fc58f0d5d01c604f828f00e209b20a7c14f0c3a0a0a0a7c99f0c2e2a6a038c09f051e01c40a782070c1e2aa2103c2090fea113c103420995361a2c1358a8f03c60a1410480bf2089053e1478257013e0a3c038868b09f6098c09384d51c3e053c13b89090fe60a5691086ae85274b746d14071851e027c038826d9352188430e8617150e13ec54d4071851e027c038819d12f6186c27d8978833b41449628507029101c634384d504da495c0ce92c520a2052405b806500e211449028eaf1f123ddc1588a1084ef414494c8dc50eae27a43c280bf258a05d426a84d909ae3ecc35286a7115e470446f8a8f09aa136433885c884c7098c6a0827713150a4638086ff12c90a3e04f828f252a26a2147c617002a2aa2146c5e1260213d2142c4d509ae19cc2c9856d266e1aba141c60f1341034e069823683c7136426b8219115a12bc0f1426d92fa183c4bd420993ee183c4f9420794fa183c53d41b3816a084c104803b004505ae26c84d7043222ac0d940bb8d3a16a4342821b04964e1c8b6805e813f027c55480bb02ee274c0b580d113fe081c10c868b133643549958a8f149e05fc0da420784321a1c34584d509b2135c339826d115e1fcc46792990eae081c2b941ab8216092a0b5c17713a606ac0b58a8284c7012c81484f712c905ae3fa81750d0e1a2c10d826302d62a3c85885590a0e016a131c6730d16098a0d5d2c513a502ee4e992c501762a0c04f8283155205dc345817513a618dc245819b0fe613544f490e91ce606d40d5428393a605dc34582831dde05aa141c9d303564b1205dc17713a64b143fa868b033e095c05d416b89aa13640b54281a5d64b1497c818f00cd09fe34e80d684f34a643e3896484ef37144b240d18d3a24d425a9051258a034412640d78d0e044c125938725f2035c02f41a38346019a136c4d909ae0864346862684ab16c40ed81951e41027e4e98177013e0954962868909aa13640ba819b033e063c12b8a8f0b86237c47585f7036e136426b808713de0864457425584aa260434484d509ae164c339826d20a1095604f9295013e09544ff826fa58a414406b92f90465095e028826b153e19dc549425584aa095c135c6710ce62a3a12bc2550d22095c46788df120e135426c84d720a24b1405f81750b862a3c2b981330d59095e348821909b2135c45742558d22086402884d509b2135c54f8a93258a19dc0ba818a8217042c0828022844b12ec0318248840b) (ReplayFast.packedGroup 6 0xc0e27d83028377125c3cc81ba86071a842d192211f7e0d64282843f0d42025c91085a31c463ed41af836f092e1a6c1b487bf0632182c2d782d10fca0c0c1b84369892e12f41b4865b0b5e16c41ea82d11c061f941b8c79900a50dbe1ac81d324421a6c04b860706d344e41b4861b0d161abc483899718d10da634586af120e265c5dd8c3b02a631621afc3591c0a488404b913906d2125c1ac81d32442025c89c92dd0632440c65685050b5e0f5416887e50f32014c17f875506be380a1b6cb610c3a31a21b5c7b305a21eec3ef435989f60d621b4c7a70d161abc48389570fda4a1418243658b26360430e8bae86bf1d9c1aec49b21210d6604b835903460d421acc3590347183435092210faa068a1acc09706af06bc35092210b463ed479d80ed0c3618845a68b8702a62ea21a8c1af15763cf4027c04f15a22afc0bd8b14847712540118119033608ea19cc5a306710d1e2d1922120190ce69108fb4865f1a347b841298b26359204bc015065e025c09482ed068e0ce465683510a06046482843518c1a2ccc194922104f10ce604b833902510d1e176806b06710bb634387b305da02b219cc4fb1575065628082d08253025c19784a31666207c48988bd0252065219ac3d50dbe23220cad35f163104a6343849523a21e4c16884c9025206542858118865f025c594432b8946244c45e81d686532b7430d8ae08633196c8834313906246f45824311817a4b742ad8256861f128c182c4ad23690bc60ef805f21c202f2177c7430e8e014a176c7af0f6e0b8a0b0c4bb02c10bae30d864885d32dfc84c87630ec2095a173c03d13150b8e168896485ab1254723413b88f604ea0eac47b1c7907360ea81cc84f31a6c34586a11d5a44dc35789070ece03c44cb86672095046606d82d4813b0f4475c4097802a0b8c08c80970d0e414406d809d046609e214ac4b71d7109e696282cd05ce414435082950c1a18d413c914b08b2168c19b80f112850a56346869b132e13ec483829485cf125432d85b10252132407181b085c7046404b801520a2036c34382e3013b1e4c8e8809d0ec61d8428290de85c745441738907203631dc0789051258a1a8421a82cd0b620b8c31a82792296168c19b894285c74544173911d120d095627d8d5680cb019487542338ce219cc6c04119857a4b14828818f01b602d62838022812f08cc05a81190946025c5138c63188219cc5379314812f1a84172868720a2318c06d8b610b2609547568c410ece1e7404b809d1d2a0e541ce8c370066309212ac2e509461a2c23d935f1176059c473861d05c508ce05a811918ad068e7df83ad1f85046697c81a304661a7417582e920a202fc06d805f049603c408c8d311a5e2e2467685930c3a20da0d1c2e925f2349408cc69d04aa046404381a308de39b487042eb8d3a12ec810824d03b6018a174c2330d3a086c1eb8687086a16c40ed858704950b9e34581370d5a357c30e8b9885cb19c43398c5e85c704dc62f40b5889202d462b8c630ce64c5448988bd18820b862518b9a85bf0a2c20442dd8b1e426a0e6c1cd004508ce24a8685025202ec26441a3854e017a08cc255034502d615e808e80d718dc15e92eb099e440c035865b004602d4094408fa5d211b497581d30232023c11992be85231a3440b841282d301e422790d5167a050c16f86a102d20a4416e8bb71b161a2c90342df8286307216ecc1d018e36120a1c14305b7113c03c42258ff201e2014c3f123f6259436c8028828701e499590d5086a1a1c827801d028601e424687f90872079c343904f23aa4cac22e92c521aa0b3421a89e9167a489419b8e0f089a1f343dd8e6b044a0a8c7418c231906323c07b83e4859b006400781b085572edc30e8d8a851f422c0b64169851e363a0a1c68700f212d48d192f900d102ce97c868723461fe486a932b016610d40b4919e80d31a7c8d8806881ab05ec71540a782fe275203ccd6f01aa2cf40a18d8509461a5c33f87f724b20aa46998d7b00f230746d6884d106a406c45a82ab176e04046368c7701e20b2c1c480a7059a02b43b88fe6859711ec26042ab8cf60aac10a8d8b059a058e24b90c680f3496469987f70cfe47a496c92bd0f0a362c5db84dd0c3e05fc0b1884500f1050e6b780d5167a0b2c6c28d11028630746d6867b109a406c24f92591a6608545db81011b7631b20a1c49f0fee49640a18d3318da11ec16ccdcb1b750b5e3a8858a828f11fc0a342bb81d60aec77a40d581aa363a16ac0e30045035606a82cf8fea35ba06ac0d5167a35bc25184491b0a04dc48988bd1ade4d7c6994277a58a066c13b905085830f5400e898a852f20fc00640d59b1e35bc59e80d5059a0a3c6728ce91b0907a60bf81fa81ab363c59e80d5014e35bc25187f5167a361409b8913117a2e6c2238d3281ab2cf406a81e9052e35b409e8c1b18d61fcc2508f151b050a5e0f480d5167a35bc3fa82c083d3418c0f442918cea19cc60741e99b1e35bc06a8b3d0fea344460e80711b0903566c782cf167a0a3c06a8d6f0fea025c6368d8513be34ca04bd05101b64b143ce80971d2a3e6427f85a281ab1a1c10d829703d202de24b84bb04360bec843811b0246139406a80271202038c1c380b71316020c02482910f321d8c38941e984360bec25d8eb9024613940b781e900da0df41d08452852f))) (q (q (ReplayFast.packedGroup 6 0x19c433982ad002a3602156c673042319d460940d781ae005c108868d0d5e241c48988bd00fe1152108c49f0d161abc48988bd06a24d7c61284471881035e06b86750ce6454400a8bfc81af035c0d1868b0d5e241c80d905b0372428c48688cd1212238441a84ad065e03e407d85e921221dac2f68d651a7e13ec6ae8621086634943b78c05002a35ac26e817f0a4e14942e5807d00ea0ab438c41a3802e315a06bc0171742035c33a86730ce22d2c00a8ba881af2d8434686af122622f41738b790d1a1abc483807f00424ce42828b8916a61e4c3ce82e2812f1d5c4434017812e1fd400b809701ae128c34592ef01c6068c57a8b0908fa16fa06bc3090d3a035c5f34017812e1fd4977821101c6025c00b87b91b790c4e33986711751084604b869d01ae0c241088313068f19cc609431386262f62108c09706121a7406b8211227204ac1a342118d16044c0f0849f268a1abc20389071226228445e9011098a0d4c22b821108110c2633a868b26dd0c161c68b78812f025c67f42e98ce60c1204bc0970fe606c404b82e925de0c2211fc2f5047d0c263f98d650ce6301469f8cd3042e129417a8ab5090a213441a89090d1622a435583c106e242a469242e9812e1fcc24b8309218e45446028ba106e20a449a08d24812f025c97781a31651025e34e80d7180a025c33a8cd31aca4d3c55a409786122e8404b8c050612349498c860d05d20dc204bc09702262e840958371233a1924489884b0612301409581b71ad605f40fd438b956a319465c4357a34a2fca1a8c39108a90c4e23e838d13110c2692b8096860b033c90342e788fa1d2a0d8c69b002a1a1c96292f9253227a43c481b10f22012c2828034850f1e2400e81b0847f121410b83c10611068e07181a302de0ee400b8d650ce60c146698cff1a7e032417a8bad253227a43ab879d1a4a0f04240865483471fd40718017009236f20b7ccff071e334a024c7b9073632d2022c287009201144c5403b80760b9a00bc4fb0d42005c0b780e30b4648847cc8447071502be87b80ae802f05bc3f980e320c213ec00b8583047e04d417881a306ae0d4200bc4fb0d42168c27d816f01c6005c00a80398072414200bd221002e1ef47cc416f8772038e04b80e302de489215cc02507b611aa07ed2b501f9038e04b844f012e435404b83d501c60f9457984fb0d4202a455d83132442168c75887d71f160ae47db40fd83c239ec07e43e5889a025a1efd07b129a0cfa1eec4fb24410cd6009827506690f6e3ab8e6685e31a0c85842bf8cea481a15bc24903b6081c2ac82f081fb078471f820681db456c77c40e3812e05bc91280fd0c6e18d4350809701c605bc22680a90c5a122422187cf02621f5c3ef85a324420afc51b92210d42168c05483db1ff60cec15b807700f62e8c0768e7d16910f6e054920d1d462da45b642bf86663eec7db8f3b1d623de41ef82bf16c50f5621c906081fb025c0b7844d01c603f21e9cb95176644545c4436b8f5e0daa07ec4fb089e02a435090d5026205dc2d1922106263ea479d80fd1d610cb630e8d7882df1fe404b40179286376400b8e5a81c7025c3fc8687015a140404b87f913d21f3c04b87f909120f4c21c844f13d21e44176929926564354068821b089a038c17d84b31d720cb41ea869b02de182a071c0a924421a842d1906101c6496c7fd8c99241a3b4a1e9d279012d0ade7648ec5056e3b521e8c50721dd0f2e91f8318865b0cb423c43b58046046405e42a785fa0a9a092c5931a0d038e07181251cb90ece2c98c9e875b19d430d91f8851f05fc30e828f0d550e7e33a933281df18740bf86ab07c2227c4894097812e03bc1bac7f5165103be04b80ef0fe6058a077c0ef012e1fcc148c793032903be077812906ea45443458d251ad63014148883512121aac30d837b89f635721bac0970fe61a1c28280ac81df1fd404bc0ef0f26025c0cac50503290dc66b5861d1741025e0778449012d09e63b38cd0812f03bc09584fb012e2e5c3ea8312812f025c31a87d504f1025e0778449012d0d9627d8278832b0b442cc409789f603bc04b812b15760c4a04bc09701de04ae3c9904d032a0d7204bc365012e19d40958c630cea11fc2ae883512124c521b2d063012e11fc25183651212244c41a88bd1b5a131c1ca8d0686cb025c33a80ef08921a2c40f83650d5d0dbe2c98c12812f0dbc48988bd01de025c9b9844717990dbe04b9139012e4c546094369872a42e21afc67502550d7631685a90d06125c3cd84f3241242621acc6750ce22ffa19cc68b18e1011e17d8046852329548e581851abd0a36483809e8343164c14840558d06155c2ac805500ba17920b5c5df05a103be27d869b01de14140b5862d0b52025c19c879b09e61a0c24b87e503420a320b5c62d22421ebc168816a867318b42d48338868f18b4174c34703a60ba21a3c62d0b520ce4174c49705d10ce63cd868316e50ca6350834686271a8419c4303959641cc58942798d42488449240ef89f61a8404b80ef06b218dc18191cf2442168c7da83290626186c13c8b248627488413c8b2281df13ec1ac80971c0a0c0c8e7922101de1e9c5988b3b0c360c4a077c63703a6141404b91cf0d364b7418c860b037616bc02982d105fe1d543b3858906ba03ba181c3590c6e0c0a025c21f1e550106020804b0425) (ReplayFast.packedGroup 6 0x109620e84250856315c5e084a30ce63e7c345841302563102215c4250856128c5e08431922622f485b442b884a10a620e8c56884b107400b868d0ce61094356862106f60ca61a98328884b1a341d289071226406c4ab88bd21461094250824526be4014078878d17d227b42239148884b1a34483901b214634fc703890686a711fc1a9931e8847244c45e8909106a19cc802838a88431a34208441da536005a209c67306da1ab21fdc9071212406c41a90a30685053608a878c81db164c5874097a0aa03b200bc0971a0e025c0a6801721aa19cc3f9868b1702343430e83fb01c62c3c65a8593073e1aac0648be712124a644f4932b11a223843ab878519da15c40bf8db487f70fec3348c3687f72e0486a8d0d0c3a1a2c86a8d0d1702110c21c8ced266233d21dbc0c90732367c40a831e812f0fec04b439f8b26031c0be82bf044e1944327885310a2235447185710b8a1d5c2094195956a033c6fc4097802e1a2c04b819501c62ebc66f90d51b020edc63180d1182612141ee839e876f43546c0861d01c6337c34583b7083310e46a444118c3a4cc21bbc21706ee4b6a0cac097029a1a2c3f98017175e43546c0861d032a337c21c8d49076e19a463143b7a1aa3604720933110b634bc41a932b26a2304a0cad0d51b021cbc21c8c631a924cc407ec4431a5d025e04b844d002d025e00b814d012e038c34587f3076e065425a80d101d6435421c848701fa10645b68ac1172a483c208441987e6164c5818af316422b4c9968b1887e70fcc5e68c1917e20a3c56943f387e61874174933d19810fce6528d4f1a624cb46714195812e038c00b90d5087213ec0ca4315984a31a41478c40832b1a2c91082910d56241c484890d203620d44198343032a2db45608ba7062a2de20cace4115c630946cf8c34812f005c22684fb002e4354345814d0fe60a4433483f3012e2ecc5d38b530b1e1aac1d68909171220d43c98ab5032a2de204bd0d5052210e404b858f1a86326c6058d7918ba0a2c0df8e8708ae3c2204bd0d50d161aac48389091216406c41a88d111c2211c04b8e411782309462e841918d1025e86a84071a9e350c632817d09ba34642e18097269910660be932681df2b1c5648ad1158612041e0826701dd10461c9828b1df9103e89a8e40876312b472f414d829a0ec468341778ff205da1d8c3fb029a2ebc20883b1029a005c20c86210c3a103a20ccb3715d6034463144118762053400b80e30822187420ad0d51b01104e3c291f088231a2c3568909166e20d466f92db1825103e00a84fb1ae510264ce905526a10ec61d883fb802e435411943b1802e19a40a68c63029a2ebc0a680170d160fcc86a8c131b0218744ce84a71212352441a842d0ede34ba196d0d522710ca627d8c0a85ff1a6c860414d89f6005c86a814d05231a8485d86210659053600b90d509f619cc0a6858f24422e9c6bc866907e61a2c4ce8c5d18162424253817d106a350c8e5842d1a55053600b87f909f61a843248909106a053407185a306523a140bb80eb1e0241c420241778d0e4a644f48bc90f2200d42ff414d802e13ec1f987f90c92242441a90d505fe05345a98bb3156a41cc5bc82911711053624687f9029a05dc1d8843907f505de33987f921aa10e41fd8177081231742538d4288131fe421c8649120e43542048bc12632110c62044098ce601fc25384df200d0fee3248909106a19cc1fd84a706850bfe1f9848d0ff2053433982fe87e71fe40d84343880e2ad466442ff87e62e0213ec05705a20d0c1a082ff21c209f402943f397ce0fcc98c842d19d910165698ab516050fee339868b0d5e0fe6484883507ef30d455a8bc0829b12d40a643f3986e129c67a414d829a3efa1f5c59315810536269814d12690f96310914686d7125c1b543b5a1c20ed219ac00f06690ce63fa83388167113c05941d78946075a1a9c6750df505be3448352809305bc0938048815f44ac05743db8c1e4062098c44f0261068e25481a287ab1fdc31543b98fea4d9a0b4c0e302d1098e3d8826286a719c43cb422f89422bea103c61723d9068e0e191d881db19d4355401783461fd411781a3002e128c5d784fb2442341c076801504fe35d43108c630466129c9ad8d4908f610cc69740ed9a0e2ebc25180ed1aea18846318353182503b69108baf043a044c0f083b90b5218b4279879b0d060bc42f0855922ba13bc103846501d90ee689c8d750c423524609847f24c90d4e33a847f26b508be0d187f5034608bc00b84fb0ce6163c2c68ba706a631740a78835077218746bc84f3002a05d43598c0a87733404253935b1a8611ec2198d2a845f13ec33980170b1e068c5d392211a02127c13f8c0b13e24e5c1178d7886a7127c2508c36861319d423f8166829f1a344ad885b121223bc959905b18ee1ab43d38767036e03c40a741a39aca005c06bc58f06f5005e00b87f519fe005c3fa8d65002e1fcc0d88ba10346035c171c62106f5035e3468673095621640df8c051a7e4cbc2198d24802f0b8c06b801706120d4c00a8d0286a72e04250868d0d5e244c45e935f19da1a3435789072036428c2198cf486130b8c00b84a10d1a035c19786af120e244c80d88bd061239049af900517b610cc5ee432f8cea19cc5f043098d1a2dec5a1867326dd005e06b8017186d0b8e67f80d781ae)) (q (ReplayFast.packedGroup 6 0x9a016c0e319bd009e345823302ce18746c04017802e010c05c817704aa009c9ac868b005a11f40ef8c2f034e0ba44ce8cd8805b1a2c02180b902ee005c9ac8255004e128c00a81e10c3a0bfa013c4a30866009c0ef82330629009e24c8687096e086c2d4862d0f3613cc84c8263032e2f24980876508161d3c1718387053a009c01680a306210c56345816709f60f9217fc67102cd095692b80b883c3351463a8c5e83bf11f423d8cbc817305dc3fa81770172010c0ef8acf01c62f4c18a801703c2418c5de41e18d1a12846e6825317ea22cc45d87b52036239c358899d036e0bfc60641df82ee1fd402180b902ee005c1a990630cea038c56f8c2f0946367205cc0b903b71fd40bbc1770086359205cc043002e0d9c08881e104aa0dc425d8e8b036e076c0ef8317062a322445d88e70d16267405c8c0c862f2fd417d83a500ae0df47318289206e0c5c5f6437184aa11fc1b380170976044474580430d160dc405c9365133a36021b3c043182609540218c6306a711fc33a8353066a207a12ac017008605dc5fe8255189e12ec08881e11d16076c0ef836701720eaa12acbfd0cea045434d83f30f1a34dc253862104a90fce5fe867519960eac24285a90c5a13cc4cb817524650d9e1d28366876f319468e43ab97fa1a2c66584091abd0dc69b0876703110d9e69b84a90d160bec9b080571cc61d9c81b87ef1a3a28bc4ad4335a6ba244a18ac47d08fe2f4a174c9072036428c6a4417780862ebc00b9063002e12cc02183150d1605dc19a8b37074e43542218c9f1b0208cc69783dd051d05de18a804301c61a8463184af05d2086c00a8d8104661874301908f19620c943d3876701e206dc835817705250ba60718cdf166e1a2c1968c1306ce0ba49704367966e4b6c66f43158086318c00b804309660eac18a83358d161fcc2438c631a5e435421c8d810822352218ac68b00860c54483899d08290c5680d90a308310ba62c68835029d0afe3fa8ba0856f1a2c59d82e915a50a1e23e847b15ed03be5ec9071057e338a021c01720c6010a05cc69d043a16a431686830f3619b45b985e123a21c2483c404f9d16076c0ef805703c2087424b8eb9067a0cd415b40438086013c5b040438172038c02187f3009e005c35087f507d62de45d0848d1966110c5b68b89215e099c8358f788173010c3f9804f002e1fd491a8ba080871a340278673062a010c07183eb0d5e03bc07186a1095e424424c868720a204d43b380b91239010e0278287062a010c5bc8ba106cb11f4195435796da0ca621e8b9486472de455a8b528087013c143890712ae23bc3d392b30ece406c63b80f1002e0e947039361070211b4232832305f6255c95987670a0a452416890cb0086014a191c5af142d0c5620e83288097012c21a42d38592472c160c18102f20022143c68d0ce61abc2c784fb174d04c61cd847d108503be48988bd121220d40778ab51562094c5a340ef95662d041af8b7081af0e6418f404f809e0b4c1ec804f05a61fcc06b8673002e4354246844319662b8c2c9868b0629013e16987f301ae038c027832309321a1c82892f9258a431c14340eb8fea334a027c04f0b261a3416987f301ae038c339801721aa12346598439088603ac2c9868d0ce60fec1f986ab253218743ab8ca5076e34c2075ccc106ca31f2027c2d301ae0dd434680d707ba035c07182d31606005c3f9848d196612cc21c804f04364a644f4932b17921e643c8836723f60b02027d0d50ce603ac221813101de013c9944039a1aa110c01c42d381ae0d5c169859315c50b4e1ab80d701c619cc34586af122622f4571837118ae0b4c61a4371802e035c0718ae30ce61a2c357890d1066242441a83f7186a12643fc8d9f196630921abc0d707ba0d5a1b2c28f19c50d5e339868d0d5e241c4ab92b30ece406c63b80f101ae038c350836506ae414497c905d003a02e4011435788460d5a1b2c0d706531fe41b240b98172412a169c4a326e10a464ab901b229227b206bc2910fe60ca420e82d307b21a3424c90c70fea035a169c29106521074483901b07b21a3485180a10fe64a644f487910f32126486386870f12086c00b84b724ae2f24169836685230a441948371002a1a2c209437186e2244c45e82910652495c61a81d788fa075a1b8c29108510b8e0d28197020e04340114291865219cc346829105c61a3419489072036428c05042e38d1a0ca433982e305231ab400a84fb05210b8e17184a10d1a0ca400b89071226406c45e824526be03c41b8843d08663304793839719190dc625b821b092a0bec070877885c71a3420e867305c60ca420e8015087a242c42384fb086635ac6928c971aba05fc9934329883a0ca41b883d98fea315a1b8c01706e20c8e3fa87f30d1a19cc6698c05090a033c55a884d10a6214480d8885108e2264851905b1a7e06dc3da843d0866325c692826702f60f641f484610f0a0c8c3ab8c850fba35ac18c93270c6a35721b8c7f50fe6058c34683f901af19cc1b880d70d550fe634689072036428c63b8d3f01e21e32194c41d084a0ca41fc868b0ce61ab431084fb18b90ca6339868d06ae108c35686210651108e250868d122622f49af900508560fea1abc68d0ce60d5c171c2e30d590d5e34689071212406c41a90a306ae30142198422885710cc98f847d179d) (q (ReplayFast.packedGroup 6 0x5f411289090d5603d411385650abe062a082c84d11d6178a077c061043a009c3f984b5091a03bc872879f253227a4962905125f21c1c955876504921d4c23c841707e103be00b802700c2041486a80a30ce619a408b868901de2b4c5ec859320e21aac486883325e211345e640ef8d1219cc0a585930d563f7c077414b8d1219cc5818b3b080a03d415b411781461fcc3398c1d167a0e7c6c54105802e009c03087f30e5e05a405190d5089a110c3448673020a164c08b8bf1179a0a3c60c41178b2619cc1cf933d05750416344867315a62c6459d876f267a03d642682f310a1037624592268127101c6328d1880c3005c013809301ba03d43f989e90f0a1264343867300c20f649a590c702950186013801701ba1fcc4f4878501461a2c33980612656435408282192696216c47081170b4e49c4455411790ba229442d88351a62068c21c834280c31fcc4f4878500c24cac86a8105988231a488488df114210e40d18c4a81bb1a1c051868b0fe60b3c0a18c6d234648d421c81751a22354c25680dc81eb024c3438017004e028c33980f5020a164c3f989e90f0a1a1c08b83d92696058c0a5c78910b635ac69288e12211045e3f989e90f0a1a1c51a8ae32656058c2578b19167605fc53941058fe627a43c2806107b24cac0b18c4105c631a207aca350285024e00b802701461a2c07a8105012619cc08b83d917820fdc86a884d10a20bcc63441178fe619cc10c81c12696216c42e88351026045c86a90a90716301208bc8e10ce6045c60c85a70bc622ac3d58385080e05fc2198bf0822f20d455a822519c5041634582cf18da339460e8ab5109a406c85184391aa503d600b802701461a2c3f9849701ea04141ec8bc1218e10e46348c4b0b4e08940e187ab11da17e2082c017004e03d424b87f3020a3014863934b1ad6089442d4105802e009c07a80a30d16070424b87f3095e431c21c81051832101c3d587ca820b4d2c42e881310b607041128d4f0f5617ea07ac0a30d160b3c6368c1d21aa10e42578d8b1aa605f406ec1bf1e39028e30b861d059e43546c5409381260f6486a8673178231a41129184812719cc030c1c101e9016e08b814b020a01840f6805b08ce0374051809324c50c463d58e6e85e7238c10b934683d3392c0f442e993d21e14777816e85bf1a2417942ab80921ef2131cda91985078625282de83af1f543e98cae82730df403683791d71009e09c84bf004e049c09b8909106a36b400b80790ce6164c19c87ab05d2101a013c1e10272009c0eb86730c2e207c484883510621eac219834283af009c0f08139002e0aac0eb88bb11ce289c13141d783ae3392155c2ab03ae4d5c5ea42ab916a20d460e8ab519c9009e0f08139002e0ba433982ab0c2e20c43d58b210ce6185c41887ab0946423c3b380270622312c9b18cf4862319cc30b88310f56207c48988bd06a2111c64942ab967a495c251868b0ce60c4430682ab116622d445d901b12ae20d447387ef0d5e098c3b3858d1aa630743d2868321461acc6368175022605c42f24311903e244c45e82aa85d310cc0f042638ce6098a155d3571839098e155881e83c304e433981e10b2604dc1528913117a0b84660813903c204dc48988bd05c219cc2c98017097e049c03c83390f56346409b8913117a0b843398593268a1d9c13190f926e63232131c137122622f41708ced026e244c45e839508a9080e05f85610405078609c801703c2098c58c86730c2e20c43d5802705d23104188847d219a32da188c67305ff128c345816685d3495c174847f17e10ba634586730c2e128c0b342639a660786251868b0ce611ec7cf82e10312059c45988b511761d9c30b86212036220444b88e7167a1abc2c682ab1af630743cd849912ca07843ab8c6d18ea08bc63b840703e603c421e817109fa32a4131817705a233920f0d0cd022646743618ee882ef11ec1cb8267063a11841f04139802e04e40bb8079165204dc483895711ba34fc0bb801705d20bfc0f040e78972039a17fc4b900d10ba63398017027205dc03c86170d161ab4483895711ba2ca417484331a7d0ba660281531a4901a697c8069258905de09c81770d0e005c0a1861709161fe491c8fc285c705fc10342558f5649ea0bbc13902ed089647088350c2e19cc2d3817d044e4bd42b085c282ef05dc33982550b262b4c73f89071212255c41a88dd18ca0894590425582ee095434586170ce61aa4483895711ba242441a8439080e031c113900e8577435469842558ce61a2c30b86a9120e255c46e8b2115a64cf4112c42d163105de00b8b3d044a05a415d41398272005c345817704aa02846b788dd0f5642040e1895d1a4a204c5138e451ad509560bb8017219a07863398c57004e35ba0bbc1390cd2005c21c8673014212a40bb861703b71eac30141778ce631b40bb84a68273076c09c86690c2e1a2433986ad120e255c46e90cd1a7d076e00b8d6f0cd204e600b868b0ce604e40138c570ce6009c30b86ad120e255c46e8c4b0ce6185c3568909106a009c5e08c65085a310209ccd6f027205dc6368673094e354a09cc68b02ee04e20d3d0d51a1105de86a82aa827319cc3568909106a10b409c40b982223aa409f4043a5f243c4962402d91fa0032013c4af0ae9005e0218baf03b6005c0bb80b90086128c00a802d08fa) (ReplayFast.packedGroup 6 0x1a4c10c821b19ce043c04988b511c2378434d84fb0cda35f42d2861f040622aa0abc43302ad057617a82e7124e0c720abc3ff0d261284673847d1a6a197c9af8189045e363c45988b511721d9c0db87b52036220444b887d18ee03c40ab90a5208232ac1f18289072e0b0c0f88177046a0fa20abc69308fa0624250935f1166255c477871d203631dc11781b9037a22d432f8d8f04322aac68990fd01f2005427d83c51b1a35f43d6817f0c3e251c6f28075055d051e3098f08826740cc165404589321a1c9518044821f0e3467340c983c602340a340c385ea0e3444d8897110a22d4190813305cd00ce0198d8681730e9417d80b8814b02640ab4081821e008a019cd71003a032404080a50102495c60f847f0cf6125c25182fb074a418c63780330fe6058c6ea8d8d1d02030c6aa815d1b1e07b431b81631b1a125c0c2911506d61e143f0932304020c620aec1c70f5636a43e5912d10b634d441a879d1f5e08a2052d257183e11fc65581271a260e440fd8c6f040e1fcc0b18d8d223e355489482730226078c6c781b701be1a3c3d585a702ba02946be88a70c2223c42fc4207a19a44a46aa81eb1b1d07ee6558391042e2aac251800d0fe6058c6c6801103db112469a415f8b3a057a0f1c66b04e611bc0e581cf0112015c08440818946078c0408c1e83d7128c48a41e39956339c1cb847d20a24b1496680bf02ea34d41f1843f1aaa220c1e0875707c24a6444b87f31c11055e1d7814784e6044c0e581cf00ae055a066c67b028d0326228801c81871e3421980f11a6a4c9463b4081995644c4673403388fe32ac251805119ce0e940648d55006638f2028c397223100ce14888b2802311fc019400d872211fc34984a3098e01fc45988b511720144518901b12ae21f406180cd20b6091495988ef02ca0164008876b0ed20d6c1b082b1001a206440482050ef60ad41e48269058a0b0c39a8080832b13cc63540cf8cf6033c8d988511132132c1e083e108c6254a0c9d0a91ad102e609f936b097604440e581cf0172062e02b80990752055a0aec59d0325054617e81088297096412d88a882830c145d041258d32487a08bc67f022d0326703936880ff128c426883500fe3822063c4a312a101be1e0840c806717748394025871a0f040ae401d9772009400e81e300662ebc5a9806f170102568968b6080df48f43ab87fb0cfe490c560806f10b636ec08b8b6080df031c33f883511a229545c490a903d62ecc2c6859b0ade13745d340338ff60a0a00ed1df247a1c1c3ab87fb0cfe1d943718751175e2de40198b8105ea00745a98485032a0e3c9218ac080672de45d7923d23be1c1c3b287530e9e1b8c5e487fb091a19fc2598095158203240378323109a214c80d88330d2e418c5b08c7701e20e0c0198389074e16342cd814124562db2037c06f2405045e914818c812b1fec91a401da446480c10d8697255219b498885cf003a17fc2d9406f843612cc91384d320ba376c49b8386804b00945bc8ba1175e01bc5a98323109a20d445a809501262e0204ad01b094602544478ac0812b128c90d8b6112a60e5c5b6832924b22e246d483c1176e100c1ea8bb280df1fdc5bc8baf0cfe4b6494c8bb30eae01bc9548ac080df128c23e80c907360aa45d3859109ba15bc46c88bd0981014633d915880671f843f187070eca1d3c16b4025804a00cc5d08b6d1702127c1c8925924da1e6c5c48bb308f6130445988b5203620d48398b5324ba09ac5608dbb16c100ce0128ba11702127c92c926d0f362e243c28bb308f6045c5a9925d04d62b045b0839505b1009624b867f05f600940198baf17422db456084a3073a49643fb81bb14762e243f1847b0eae130404a88b3116a406c41a8dad16a601445b08c7701e2020c0374033804a4964936879b17121e145d9811716a60e8417d82d50cfe1fdc05684970fc60aa4019833b20a100963fb83a5092e19fc3f18757004a1f843c2925d05f62d4c92c90c717122ecc63d83d3077e0a5208bd115065103f61f78c1081df19ec9cb409d8fb636bc168406fa3fe114a019c7710e8a0a6c019917a80c30bec25b809c807304945844027804e00e408b8061004e005c6c28d490c2e1a2c25487ab01de192c3014061886600e4013811700c203f40a58151094612e430b84990d1634bc170847b116a22dc45d81671102211c47382330e82016c84c8b370eae039c037843d0766337c4c5913b017e0c7a0a8c0271ac9052e0138d650866009c631865f1a5d045e3fa8d6480c303f401c8433004e084416f8909122620d445e806105c234ba07ec027002e3612034c4b500d100e608b84b501fa4b1482892f921aa4d5499590e7007243c40a2824881fb005c01384391b0a0cb46a48c13038612a43d5815101f9045e01380170872361486a8c631a92360407ac4af062103be46e81c304a9028e180802280c30edc5fe4027804e1fd4030409388fa127c4fc4061804e1fcc00b806101de03d4343849913d2028c1678789218e1e143398d251ad605fc2d385c5040e237c47485931142215c59490cd0346024a07ac11701de01840138673002e30146b78cd30d12185c55a8851106a211c48486ab0b262ca434f81130c2e03d4232849304a234940db817b03f5045e24b80ef004e005c6028d6f01eb185c34482170fe619cc8638d6b0b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x14240a8802280fb0a2c6fa8cfd1a1e01ce23f81ea80bf34f45fc80ef1a8d013e64a8bcb01de327201ec6830f3a06a427983fd111211b43ea8f59049900b63f9803303de01d401a8015003610cc01f879d24ae125c02784ad01c2017c01e802d23ba13e40dd87630cb20cfc237807c805b00d400a807508661e7401f803324ae1fcc02784ad01c200b4145805f07ae01cc1fa906120023fe47a587d50fa61efc7fe8fff2006145c3d4880c80e700d424b801500ea006c219879d007e00cc92b87f3009e12b4070802d0516017c01e80730faa1f4c3df90611fb640047fc8f4b1ffa3ffc801851701d101ce0f790a7035a006415190011ff23dbc3ea87bf03863ff426785b91b1100f600780df04f60a8c19e84730fa60ff401e8e8280bf00542199061006a125c01981ef002a006c92b879d014e474432c810701ca0cc403a84330fe6013c01684ad01c20c9c8ee866f07ea36c410e8dc90faa099432e865b051600fc07c81b7048e02f402f810d00e60b0c43d887d12ae228447588b903c2115c055810f1ad904360f78f8d173e04340fb8eaa821b3d349cb8c1681cb043485383fd08da0f340728db0821b09342378345028a092a083c015014e474433786590cb600cc01a801b24ae01d40f784330fe6013c25680e10f3a087424b800f01be09ec63f82a3068a11cc23783fd049a1f4c3df8175007a222438983cf03ae373c2808107272e305c30f8c08820f35a430f8d5a814f00d400d80150f3a0ccc24b80a707fa11b433540a7806a00cc00d925703de029c00a8035066600cc92b807508661fcc02784ad01c21f4c007803d05463372070c0e1192903e60b981aa80fb0d0476380df00f90396736805681c32f2c4f88ca2814f429c139407da14e0932027ccfd17ca342c67989f0805b34f467980a68037006c2218014803700d400a801b005a013c17d83a500fa42a424b87a31d0200cc3ce87890b321d84637866f03de12bc0708c031a7a35a40df817d0d263c743068b9f25f6095c1e540e1983e355423f80e102ea103c11440e1837e11fc6c692fb1e1101f6070868713d240dc1e3402d802a013c0f687f3088e31bc01a8015006601f40168d3d1cae04ac6b6402d805a355203ec0e5180634f46b48c9502fa395c4588d6d00fa13ec6ad40e5895e029c016ce3118e9006e0278015006601d43ce801b13d231bc01f84af1aaa35c460f847f205e130200dc075007e00cc02787f303da006c62a8bbf18c23124016867b08fe4e5c0f581750329006e01f8d551ae21a4c00d40a797f227c46a64075888e0052027c433002900fe6b88d13072232aa016cc55177e319c25189f0802b08240198035002a0bec1d2802d1a46358c0f68c030cf600fc3c68d3d078201d490b84bb0ece0df43f8804f1ad901d66018c550f02390201fcc0301e2044462a878118ed00b669a803303da00d400a803f074a0bec0f7802d043a044425d804706fa013c118813e805b35541e081ef092e00b43f981631baa06bc5d88e8103063ce41b580050fd2307c6378d8d10ce16e463d402d88f635542518c75005900fe01a83a505f6125c3c684b7020e04340728061210e015c011827d067a00fc14f827520861c8c5968caa802b35c469a803503da11ec00a8cf3006607bc24b8075014e1fcc0b18dd51b0e344c6aa8c6f1b1a307c0d78bb10cf60f0408987c3042e445410a884d0f0a22a43ef834d069e0d2c7828f0322562c02053ccf3040600ca03ac1ed0066005467981ef006a081c3f9816308a60ebc0ac8d13043211ec6aa83c1037e09b4720402d98c207ec5df4015802a084400a8033006a128c0f68d3518de080c23d87f302c6363425c8c1f02ee4bbc0db81471b1d00566b884af006600546c38d351a26307c33d82150722029a00ac03501c2262c0ba8033095e0ffc0f78d871a6a344c00a87f302c627a46c687850cee29cc0d88d8e802b11ec55584af0d2608649af865f045e062445988b51b1e06f40dc876b2036255c00a8c7711de13ec6c680f906b635f4404861f078a37943d68075005908468668c54840f12bc101cd871a6a307c0fdc67b1f3d00ce00e844f006507b692b803483d3023404441e78f1e4d5a0d1c1a30386184c0f441938902225c956880883071e0c0f38f2e82b306bc0ac4177822609220accbb11e6d00d60ac8035088635c20acc035041235c20abc3b112b504ce2c68158821f1a3c3d588dd1c8a1fcc0c940cf9e6e48147ba4035806a361a055c4a30985024e0b28183001100d625f803319ce00d460f84a3012635548988cab0156111c69a40ab842e11f40bd80ce8127339c01a8c1f0946024a053c43d1955024e21e9131195500d6673847d097e00cc0f78687093200d463792c520a24be40ba80bf0126355405387f313d21e2486387851a6a43c44ea813f0186344a053c0931aaa00d463784bf006609fc6c787ab2102070c34788dd1a6a257451388131c8a3632049c035219a31ba01ac4990d0e339c23e84bf006600d46aa8c751c821fcc42d89e90f12431c44b87851a6a029c6c64035897e00cc25084990d0e086c673847d02ae1fcc94c89e920be1e248638bc90f0a34d46c680ab02fe1d4c01a8d13096e44cc1df813307120e5c6f3837e806b1a1c3c48d35097e00cc24c90c71b1a05fc4f48785094219dc5398d8f25321e445e480350eae) (ReplayFast.packedGroup 6 0xf0421f8d3882af418c01881d7042e073c0858b0b167a055c57f403383ae073c08584bf00f2076c0188033007a071421f8cc68067076c01881d7042e073c0858b0b15fe10fc01941db83ae073c07c81db007a32fc0e281d1198d076e0e7810b01f22c540e281d11639075e60c81cf8216073c0eb868b033241cc41a890907b64e0430d82db09f627246ae41d7839e042c25f90630062061425182ab1519073e72681cf03ae272460241d7839e418c085844f0ce22fcc03c830f0c1e076a0e7c68b20c600c425184bf0216073c03c8671038613ec09541cf8ce21a2430781c388f6059a0dcc8dd17e5042e86681c320c6042c33491290371023634592e9093611b40e992eb0cea4e5c18481750c1a4afc04682128373085c01881b91a96338468480251acd06e610b81b9038a331c6788ded1a89071646e901703a9070e8318031021643345fb81c3225230520e1c8dd12c222f40ea81ce821719c48318031038641cc2418835116a32240e2408d811a042a0e1c66920c644a486681c3183906e683190cd19f234e40dc8e58839f19a45ff41cb871a07aa0e2c66901f207140e590630cd644a4866849b1ac2333c67d823f1a75072e0188e051a41071610b86890c1e169c0cc8185219a09cc0db803f1a6e330c116884d10a220d445788e312120e1435441c3833209cc0db81c3116600fc5e88481180a1d2c5f341c38bda255c03641579c9a00ce58e8157006506f61d88e58837333341d88d388333418c01841779e4e0e5c5e64173a6e22b8a09fc4a108fa1a340b3412d98d2183c636410392124c2c04940fd8cea0d7c25080fd04b2081207cc44900bd02961318cce8147416c0048c768133071c1174089827e073c0e5930d0cc64dac08884bb011a0264044812d0145017e013805f0866009c0cc81ad02c22d8203ec0a50866009c027819901f2110c0b486890372289c18981730d5e183c483901b00fa05dc0818b568373013c34481b116c21abc0c1890681f3110c0388199002e009c07c8433028a028472b8b6081f3009c0cc8443035a2d845d780f917422de45a9884d0942406c0288da916da10bc5ca41619cae2e5203ac01702c201d45a741b18cea19cc5a541ad804e005c5db40a38146398a0d5c4850cea08a2027c3eb009e2af20d4c3a505f6123c496419987ae418c006c443001905ce0b98b5c832b395c5c5400d804e0afc006407d96b236a45c5400d806202440a3802700fa2e845b08219134a2d4c1af8baf1cae00341ab407d8d0e38ec5138b6109562e845d9867107b6183c1928913038e22f4050842f00fa11520c1d01b02ef36a45ca41739cae2e3a0b0c02717550566255935a828f043c2248145804e2eda095cc190c36302a087c449002d04360138b9c8123024467640ed841a213201cc0ed0071042630d881e812719d4250868d120e242480d88350125041e2f98d1081271ac412286b30126456207ec68d20361ac412290ed272e071401780088007000c0ad40e18cd233fa018c0fd01c200c42278d2481ff164c69740fd81c202aa07cc323175d03be46e8d3e81c3112407040e9804e2e82072c60f16990386018802708862e8205ec8dd17150296013805f88860afa01ac6170c1e2eca018c05f19da00c405e805f0fea00d41378bf0806b447c894847f1a5e34cc68c8ded006a33040528c8c819b19ac23782730efa04240f440bd80be02ae0138b88814f162c2f7927280bf017c048c449004e2e02045c391179901f61c88b6c80eb2ad45bb405f806212fc02f844900e3009c15f405f80be112492b807100e7009c5a9407188fe10cc0138017172a2edc01a844716d9017e224805e80db101c46e8c1c80bf1fd402f879d004e005c5a9843312ca41443ab80bf16f24b1c5db84071cd221fa02fc223093e12fc013920f028203345d7404f8b262eba023cce3007a306201fc7ab11ba48442f14035872207aa018c031007e00d40188047089233b2023c449008e09dc5f840478fea01c46974035806a00c401fc449163100d60188035007e33b201ec675007900fe9668be70cea32d401ec4a30fea367201ac03108921fd425f8035007a01e46608bf105ce4b1445d819f11ce0f6c698403d806a0a045f840358cea404c660403391ba2c72018c027171212fc5d7801707d619cc03c83390f5610cc5ca402d8cea1c8200dc4a12685005679e8f2f03ea3a7a001c0910116008a000c035092e005400d821d00020bec1d29217022212ec0238dd70eda0df41b180df00ae1cac14c806d05a2058407e86592311000600d8669006a495c00a803300ea00fc00090a90f1219bc0018c1f02fa3632001cd710946307c23f931b098100060198075006a0054219803f0f3a495c3f9802d0d0604ac01e80011aaa1f542f285ad000601f402782a31b7e01b476580311e6207d4750404f83de3d2c7fe81f303ee3dbc7288ec2800732545e58073194d000601e8035002a006c016812b0d0606ec2da87f300ea10cc01f879d24ae08f41eb8307024e05d40cc81a9009e017c085807d0f7e46e48308fdb1e52400480186c70eea24e448b882b0002000c07f403d806a005400d802d02564134341879d086600cc0f78497066600f41fe846d0faa17948c88661080100f601a801b002a10cc01981ef005a41343ce83ed0f7e438c1688199092e0ccc01e8337006a)) (q (ReplayFast.packedGroup 6 0x137430d810712121aa4328864f04c1041e46888e10ca503ee96281750ce611f4228843f0946140c26288b51176225c47380fb020e163c8b04107988a30841e092b881f730fc0848c3a81db031c005830b0016031c0ce8233166e0f7415240e1893a130a063c0e10066002c0938079018e128c9b888bb11ce04dc63140e181f6038403c868b08fa041c59980ed00b22cea076cb3301d9041e01980f915ae071421f8ad881c3038407dd29500150166250821907b6169c3078907115e4d6c22c908f10620c942a9855500b21c743ac40e181c2002c34592c520a2052401e8d851b1603ec16e84ff1af503ee48988bd26ea1144654403d9cae00f2076c0ed07b63602076c90701fa04fa070c03305ca1a2c1b2812d0d59032e07c8287065502c621f8cb6809312842638389073a012463e80b11991031e12988b3203636a401ec43f0141009633981a0801700cc0058025007a334c62b868d165204a497040af92b6216c48480fb0d5902266d4807f887e34fa01ecc05004b02240128033007a0d7c61a4025815e02240058b0301f22c64012807f072e2bcc21d8b2080ff1284346847f0cea085c87f8a8d098e01fc09540af8066002c5714089806602245e08bd908fa0e6c4218c12814717cc03c408980162b4a02ad13724c20d549a2400b801601543468089180a334c67f8d650cea12ac55a884d106a406c4ab890904861ab4357858f1aba13ec1058d6e811b02bc0b8408980aa1a3400580890cea02346698d65156a213441a901b12ae2424357858f1aba13ec07d8d6e811b022433a80550d1a1ab44848835120e406c1a4800b024e03e482d8c77011a28741698cb8811b241c80d905b121220d433a8485035646cc065816520360864257814b014502260058c0480ab00cc62b800b801602240468055018e03b433a868d0c1a337c0708ce509f608341468cd681db002c044808d00aa031c07c860d01da341c55a884d2036255c10686b1020e4a22076cded00fe34ba063cbe717b20b9c459901b0d62255c306820d251217cc60e4055811a0224005805501c218340998349018e10fc6a48d5301da0d0a099c6750d1a03e469781571a661abc2c784fb1a550386346847f02650156046868d011203e45ec8bf11826015433986af0b1e302c27d8c1d08fa12843468e57080e10f40bb88b312ae03841174133845e17cc0f3412b916622d40c08179203620d4358824522b24c2c00440e18be64a22046c03301f2310461a8bc118c62ad441a88b526ea0754612843b1895022615680890d1a1ab404680f902ae2fc2069cd1b09f63482005c00b1ad6002c069861b0c1e0dec6b740d380160d6401980f918ae1a343568909106a301406980e081fb406c4ab80fb8416416a060c675030a4e5a03fc02508fe19d4250868d04320b9c1c6807f11662a34115901b12ae052c0c0817901821ac412287ed0be603ec14b9162804b086401280c788fe075407e88b280db255c02c82190fde1fb438e80c7115201b410283c51081031e17b82f90eb101b610c820511520f0c0e4400b82661a3489c806d0256002c66f8ce320e620d448483db05ba339427d8cd6801704cc89c806d0256049c0058d811bda0664686400b894201b489c812b030a2a341c69073106a22d40ea868d12121abc426901b0d6207bc09386ad0c360f6c12280c7001504ae07c8cc10d1a03e40ab86ad0d5e16346978d31156a183c41a814f1a6501b689c806d011a3064095860f034f13ec60e4199954211fc33a84a10d1a0d2498f88b3116a406c41a86b1048a08a4160822a801701642cb88db105620f4005415788fe0cd202ac913117a07549ba8054826700cc07c8c41026631a48398835116a30d40ea9375184a10f4625413380662f02085c4a3151a061463440e1a0e632e2069cab50356357c0c28d1c811b128434681c2811300cc1dc8bc080db03e45f840558942015421d840680ab05dc5e14033889e0874019808900da01e434e81d322461cb428385a90c5e0154178408980664a54044869f20c640ac018808d042e054c66f8d07037a3522046d06300621a7c8158407038a113c60240898d3e01b4831902b00622b4c10b8b03161e06f4590406d887e01b4664806d011200cc21f808d0187435469f408d887e418c67a8ded1a91022621f840680db00cc061806d011243548948cce811302240468ce4811300cc069912917a901b6061868b033212a4019863f00da085c044906301c20ec44ad87ed0f4e41bc86a8d6e81c316d489481a719f5022633a821709521a2c046802521da25449b280bf1a0a1abc0888089026501b6061803301a601b486a9129180101b606183ff0066034c83180e105ce22cc4ab912900d90386069912917c5030e0618349006223744b088bd01c207543348cd281c300cc06980c3094a0d2401883c111ba256c87e82170902072c3348c04818723744b088bd0332075483180e0810b11ec0f54029897608749628687010a126448e8301005211e200fc013033606cc00f403380664b140c792f90402021a023c2f5071a11ec06182e713aa22d43c288811c4e2592019c1cf03ae00cc4e4810b0d16011c66692e10b2a13ec6ac410b83ae418c01880331392085c0e7810b16162bfc5928025087e2c72019c1d7039e00cc8318157089e00c4241867519f2333425682f506ee) (q (ReplayFast.packedGroup 6 0x17602c805d0015020672b8d3680bb16740528645010213fc02e4059807e0024346808b0cea002c24b806d0d5e016448386370d36265c282865b0b5e02b416884cc80db35942c78d5c80b3002401f868d011619d4357890712ae10fc02ac0ef1add00be004803f00160d746b78e5700fd002601f8009005e002c1d2805500160534045847f0cea01b40058349014a022c23f868d0cea049c0608059011a1ab4283809d0c3634aa04ec0d90322008a046c4a108fe085c081405980b2352472b8d8480b31a3402c8d7b065603ea036c68d1b0235e4195809e805f002401f800b074a00bc02ac59d00d900be00583a50139002601f84a1011611fc33a800900aa0234017838921fe2a3426388b3116a20d48ac84fb01fa03242af8d84819303f497a85b71b15023623f8675011a03240ac81470c1e18546bc40c988fe19d404681590192163c30d8d80819335e40608d2a811b02440608d0c80ab002c004858d092e1284045847f0d1a18fc84c879b0d0601541c48a8d098e05d445985e520361b5c0464055801200be2c6806c8013022c093868d0cea1abc48488350d664564017890720361ac40b2913708fe0154520800880db1284045847f0d1a19d47a992d721d900fe01f8c5701920e24045847f00160e9401f84a3098e22ec4738a8d02ea01b42c681330c8a020408580df028e043c09687d08103125c84c879b0d06179c2f284ed0b5a0204046406d811603241c48d7e807f002c0648389011601b48668273019a44a40db858d021204ac6b78d3f007e35aa095d129011603241c4800b075e0e9403690cd0cd609cc066858d021205542ce92a708ca18fc84c81630fa60ccc64b8d5d1ade18546574109890619d44c440c9827e04540af812b00160324627813f0d1631340988c5105ba241c4ab814d188646b4254810918a504c6005813f013b029431f82fb092e04c40b1868321320f7c02e8509013904ae09f812b0d1604fc0a5808b0cea002c06481330d5e05342248c41122622f4484883520e60754623414b8d16002c09f80c9029604ae0458675013604ac005414b8116002c17d867502661abc48488350d6605d4098413f827e002c0648c56827f1a2c00580c9027e052c0a7808b0cea1ab427d812c829f022c33a813322c2052e251808b08fe244c45e84c7121220d40058c3718d20e448398c25088a037a09fc08b08fe002c3cd8683094604fc6d0859d013618fc33a91590d6602fc0ba815b25be179427685ad010104fe00580c90946022c33a868b08621abc099cc630b1e3172098c4970f360f7c96f412b874a167408a815b094606d208bc4fb1add037e0368c40819b078c06f80cc80671a2c33a8032821b11ec1c890b881030294040408b889e002c92b8c05022e2f040868347001611ec0958be700aa304c2c78c0b034e11ec0ac84a10d1a026407e84071166131c21e808a82571a3423d8c1306561abc2c7814d1816101c27d80991839045e08690cd2252101c0e28c1c821b11245f84109822a002c1d287ed138a1e9c3b38cad0702452414c818a820f0e340ae40ed802e0432070c47b01c1013e027801c81b3037c0d440cb804e06c2030c21f00c1031e3fc811681730244675400d87ae0032052c0d902a1009e0f7802680db02e401840498ab2412a019d0d3101d002e22780490066002c615868d199619cc0638af90b261abc483901b0d4212bc84885e920b631dc21f87670f4e06dc07881090149002e07c8033009201b4063800b18ae1a2c24c86870ce62ca42c986af120e242444b80ed0eae1f9469280cb0f0a12041e0830d040903b601980490016031c345806d0ce603b403c929318ae2ca42c986af12122344483895720361a842b8855118ee09e495940ed809200cc62b8e570197012403f40c780da002c9629051029205d494a80bf009235ac27f81071ab902c6240826716a101b66b28049825602c407680c70d1a01b40658913117a075402440cb8ce61abc2c98b028093244c45e80b108f603b4063806d0092032a095c06d19bd02c607680c709421a3403680f90d4232f457b86730b2644dc35780f1120e406c4ab86b1138a4a240db87670f4e02c403c81098c6e13ec2d182928163031c34680f900da32f433980ed15ee164c357890720361ac40e380b081db002c063868d00da03e494a92c520a205d40a480bf01da10fc281812b0ce604c423d931f1176239c08486ae826303e465f8107197504ae0ef8cd9198a3354338861b24c903b60059051258a052427f80ec8213163c66b40ed801601b40769051017e4b140ba929519c6041c66b40ed80164a5407c80c709421a3403681df19b2336c338860f02cd031e345806d006630bc0768ad50b2603e46138673018e1aba076c00b006601b461780ed186600cc94a92c520a230c40ba80bf0292041c2818c2c81db00cc07c8c27252a30c41ed80c7922622f40ea843f185101b6076810900da031c00580f902622c6409886730d1a04ac45d88e707ba1aba095d37503aa2bcc21e80a0821301b40768033094605cc45d88e7026e2b8a07dc58f05d501b600580ed018e03ec339847d09421a3496290510292049c2f681ef01f210fc281822f263e22cc45a88bb11ce1abc2c78d2b2036091441a821906860ec403640fb80164b148288149018e4a54076803301f203ea083c6730b1e) (ReplayFast.packedGroup 6 0x2d4c04dc153175d01fe03f80250cd22b04048c44f00ff01fc048807f00d2049c006800b02d2009401880af0136071445d88e7026e027a057c0250062029e0068c0502a6359203fc07f001a000c04b407f801a00240058169004a00c459481c5087e2c82034c02500d2009403f80890123049c345802500622e840278091014319cc5d7407f807e0094006807f012d0246006849f0275009601f8024805b1a3400680ae804b009402d802d186e12b46368c630ce6003404880550bd21eac21f8c4a813711ec1b4409195c6009607c809b004a341c048805b001a054c050814317c502860138b81001a04dc48380fd0122029c22780a0814f003433980a588f60bfa050c00d1cae10fc677402580b603dc0068025004e321c6c28baf0f56027e21f8d4881372c3c04b809b013b113c594409b966e003402d8b3d0ce6395c58c847b02b203f4459810d164210f45794097804e2b0204ac407164234fc6d68d48811f00342038c4b16420d7c69f408d873630d2044c00d00ff09dc005407d97ce36b4683407397be120c67b407197e6295469b405d95820e6c5bc405b801a005c071800a808f00340058b7125c62d1a022c303164900fe001800d8fea0114006803f1a4a112403e40458886113c055803f8fea1fcc023800d008a03ac07182cf0d12016c0b180730c1e04a402e82e9007d017604b9072808b011c0388451008e01741eb8307008a016c00683bd0fea0a1464b4073808e1fd46b5405d808e00fc02e818508a2016c183804707ae00341de87f5192e099c1cc80ce80bb1144023803f00b64b944298885018a1fcc3fa8d6b192e32143ab80d680b7011c0068374808f009c023805d089e00340448b790ce2038c9aa8bb70d16013c016860f0d56241c21c8182808f1134006844f00ba016c059804709021fcc4f4878521aa01cc612836d18d2099c03b817f03fa21241f4407380b6017486a8073194a108421c80a080e7016c3f9805d13d21e141118439080e286474d80b080b711342278b6d011219c402387f300ba4a643ab89e90f0a003400b804f176e1a2c307816f0d5605d4484898b110202fc06b404780fe113c03990d500b605fc33887f300ba27a43c2800d008e227446b9109167a03445718421011710e4590405d889a0174013844f001a2d4c33a808920e620d44848b7902d21a2c307804f0d55022686a844f17650176013805c80db1234036405d8902022486a844f0fe62d4c06292e510a62144442889916da0e6402e818517650226227802700e501fe226800d15e501ce0068ac080db0f5c1838267215e3cca02ec26701ae0c6c3ab846107ce47c202dc00d1675007e975808f03a6007a02bc68516bd01562c98c6280a311ec1ce84c0805f11ec7fb400d801a00bc00b400d801a00bc0a240478902099c1f4402f889e1fd4017807108923492017c07100a200bc31b83d70fe6301434584fb00da011c341879b24163212028c19d005f0b3c006c7f3001a48d4038802f08921fd4692402f8fea1fcc006805102c6418c1ec80eb005e00fc6b28ab5109a406c0444051805e00fc02883d90fea35ac896807e80a3418c0064047811a357201fc7f518090036023800d007e0144048803108722e2415d8c411a3212b41884051807e10e401f90d5004e00bc0238051007e2e545d98669012901462038b5303463062023c44f007f1fd407487f500fe00bc602821719fe1fcc252803f18ae36a40e3885b10ba204c3d585e31ad642a40b18d251cbe334a01fc02f180a1fcc01887ab0cd609cc23281b7218e35ac0829072805f1fcc01f868725321d5c0179257209e468c01380bf02ea011c2268439172a00340558b7916da4b0c5c04047889e00be03887f313d21e1494a9051258a05d40a484ff0fea00ba01fc7f50fe627a43c28499004e037415f823720a24b140ba814909fe00be036816f1ad5000e0018027001206b40b084390012009c5d08009004e2ebc004805f004e2e240048017004e2edc23d8673000600bc23d9369000500be07e82fe800700240138b610cd200240138b6120c60024013802f0006011c02a40038012009c0018b60805b009c5b040038012017c0138003171200240138ba10012005c0138bb7001200b40398027175e00240138b79094607140288356805b0e9425d8111043a002400b803f09c9000e0138009005e2e840048027000600b40a08b80800700240138ba100060e24016c009004e11ec5a9821701961a2c0d680210946044c34f858d098e00b445989572512015c3f74003804e00240d68ba10012032c34480270012071402d8baf0b1a0294089858f172a000c5d3405b88f6138202bc767014d000e25c824903ba076402b800280b307145a240558012003400b92c5059a044c8a28272808f002489780e900b6005c0139051258a02fc0ba805516fa2ddc0238b9080ab002489780e900b6009c5c08141010a2e5201fc2fb0f1a04e2017c00d00622d52004c44f001601541d28115005e002401f868d011619d40a680590a1e026c2ce815b017e13ec02e86ad089219d448488350592345472b80d2811b35ac1d68d24805f002c02a814d005e002401f80c31cae045a02ecd6b0c1e35ba02ac05d00b2002401f868d011619d421f80550d5a02344268d6b07b641cc0a38d24811b13ec07e8d6e80ab241c4ab84fb00a9)))) (q (q (ReplayFast.packedGroup 6 0x34d43408d33038212648638d310c26126402181ff1eb5002e0018d350d0200dc699800b007e494a01bc0031a6a1a5412f8036807f000c69a87fd006d00f600187fd1a6900e600187f71a6900de01b8029163100de00191051a6900d63fb9218804b19fc0124033800609c2018c6811b4900060018000805b000c93b8000805300a400581430c6e1a1c07980088053002c0a1863704ba00a4001800b028604d497584a309321a1c09e802d0fe622cc48e895700921d9c9598c6e805b000c09e87f326e2339a014c00b02860bb4005814300520af408d8cad016900a6005814305da002c0a1806b00520f4482840298016050c15e8637092a0a9c0e692dd06321324283819b031e0ed2005d2cd0016491c3fb800b800634d42278009001610fc01880290006009c09e87f3005a02340428c48805b000c01640318006002c01b8c6f0006002421f802d804e04f43f9847b0d1e02646aa402780062cfa012c7f70159002e940800b259a00860018d348017002c2f6802120a212643438ddb25da4174962818f25f24214043402184ee002a00bc63b2489002e0059281001b000c689400ba502000c0058c6f00061a3c23d8b3f000604f43f98d508017002c924800b00060f5c104400ba50200266b8800381f2003400180170156008401280090d12003433a8027002e03fc357890712ae002c46e8d18804b005c58c400b801a002c012802d03a200d2016c497004a12dc4ab82fb001a23bc02a8ede804f005c0138d31002e187430780091711009e013802d002e2e22016c0210cea003434586ad004a002c17d803109660e8c019800d004a002400b9063120e255c46e802c8063005c0108675001a1a2c356890712ae002446e8d19004a074400b800d006a00c458a835f1a3d00d600b8c408063005c0128349001a00c41af8973012500c600b8d248043005c0108bf0802f003400180390ff200942468cb3006200f486a803f004206bc00b803502d21a845b38bb702f618740368ce0807f00e486a803d0062008401f861701c900fe013805b169d00f601e8039801a000c01f8039006201140348045001a185c0e28b94808b003400481c5008a011c0a98d48808f00340e28b20807f00e4018804701da0094006861720c600fa023c0310072011c012800920c6003402781530102015a027cb1b1cae2b6a023c0211596013c5a38617008d013e010800d001206e44af88e7026e2ff201cc00d000600e421f80530cea00342518f9f09061a2c02784e080a710fc01880ed0c2e2e8201cc00d000600e2023c017180100e601c800900d100e601880210c2e10fc5a94031801a000c01890d500721a2c010800d00be014c33a86ad120e24244898957106a22f43b7805925c6054c02e804703aa2dba02ec00d02d223745c640599572075455b40538072017c02e8053080e0164034c01700f1016600690810d1600840068b45038a011a029c16900d20084006802700b2014a034c021004e2ac202fc00d0012017c03487d102a6241c4ab88dd1a9101a602f8009001a00841b78649120e24244ab883511ba025202fc00d00121a2c01091cf0d5a241c4ab88dd15920ee458d40398062435421f800d004e00e404d80968073008401380cb00722d1a02ec021239e00e456540558f4e0a7c3cd816b2131011600681c5080d00e623d800d05fd00c60109139001a02940109139001a1a2c3568909106a00c40138021001205a403a4031804244e4006868b0d5a242441a890712ae009c46e8031007200f45a28ab702a62e3201ec48d004a12cc006800b0746061a01cc071008900c621c80212272003434586ad121220d405380448043009c010402d887230e2010c02d024e016c0a180550062017c006804f004200e43398b85038a2e3201cc4a3001a17a43d58b94804300c40168127009e015402f803900ba2e240508020807300e4018802d024e013c02d814300aa128c02f8025001a01a402e8b8908f600842638673007a2d6a034d051096e018408c8435053a1e6c74a886116c10156016812700b6050c018800d175e2e8409b890712ae237421c8b9480a7003405e8053173100fe0ca8b58807302dc0124031805a00e40188069007e128c012800d001600dc02a80730ce60b943c58c3c80e70094006800b006e00242f487ab089230e2034c03f097e0024012800d001600dc09381c50062023a02bc00d189e46b4029d08d026d00fe012800d001600dc0298055006200fa029c67305ca20e4627403f80121a24012800d001600dc357890712ae113c8d6403d801a22cc45d80fd15cd00c6018802480730024006803c80631a1c006800b037600c2016c03f15820094006800b005a00dc00486870376112456b8e5700622c42016c3d7004a0034005849500121a1c22781bb013a0714016879b033e015c31f890121324b7c06d91010ec2117419b915b0b5a16ac02982ef04761144150843f216a2ba2016c00d001600240128037038a00b40188ad8805b0024006800b004a2ccc0168835038a0254018c11b0d0e0bec24a821b096e01848438eb90476020c14e8121023d0026006800b001205a2012c02700d22e04227807f011201a419781270d1601a40128031001a00e43578909106a01f4039408980d200340018b0e80ff01a40128089170101a6013809100fe01a40128031001a) (ReplayFast.packedGroup 6 0x7434e81a5032e019c34280bb270d007602080a1008a00740384045808202643f980110006011497780470246013c004809503f600fa027c0a10081011e01f80410132011434e80110fe6000c810849b03f6017a022d2ef008202643f987f9003e0154020906300d6025478a4041800202b201bc001003500be000802c803f0004019801a8023074c31b91291c0a272434e843f08a211240369123063213ec6568a51003e021c020802f0022023c01b8091012602041c8828b146e023426e83bb1ff100464e48e05225210fc228844903a61a7403691230c6e0c64528801f005e32b4043804125d2126c27d92eb0afe28dc04b804500120044037807f008e0a2c05c4045887e011404480570516011e7c68f8b0a223e22008c01100de01fc028807d00f622e4145887d1f1a3e2c28e82c6805f011c02c805b009e0174029809720e6213c017407f813a015c008808280df0224042801100fd01b63df863725d601b42bf86c080db4bac3df87a708a23814224843f225227240788099011e01b40488093008e0e441b988b3005a0382026c1e50099010e86d80008063167c0004015802a00c40f881f71eb500c675981f31d49009e0219259003a359424680430cfe005c0138003087200c40458d491b0a068c6c0401d813e36140378c13004e000c02180af18c6496496c8017003a360204fc04300de304c340803080df010c811809f094636140138003014a006c0219259002e02ac66f80c5073601ba055c04324b2005c013800302c649b46c087850c2643d2052c0a5004e000c02180b118c618c431c8d851b02007405540b1814a18340138003008602bc609847f04e606dc78486391b0102be1358042814b109c021409f8fee010a037c47f01a9009e93580428037009c00d8ae300de09ac569406f804e006c571809f0bda0634594806f167619e425185a724b2040400b8ac10346184c10a8b2124be1e1493680b2813f02b459e408b8fee431a037c0270fee01bc013867f00364c0c571406f8c72009a00dc0270fee009c33f80a500362c84037809e8037006c21f8ac08037009c33f8031016a2c8405283c1015e022c59484a108f6086459e914f003602c442d849703262c0a05ac0a501162ca423d80ad167a006c0588497016710f493340b181162ca4052865f003a1fcc8638b3a811702b459e80a521aa022a057c17502f64b14569408b9676068c04540ada046009a052c01724b2009a02fc7f70ff2002201ac67f0d7500c63fb92288017002c927805e803b184c052400b99ca017c30686430c722de46718035186a00745ec805f015a05d40bf8031001502b6056909d19a502b621c80f51991007602f8223003a02aa01ac05f006a09ac5ec403580be00d4055d259002d00d602f864316f2088c00ecbd9003a017c61a8035015612bc0568ce523b619ec66f40ad8cfa03ca055cbd900be007461a803502f60f5c0f781af19c63cf483986130c3e21346728cd7203602ac7208cc881571ed482d81b7002a0c6429a92d2806b120c30686310c72339467181c11e11007602f801d0c1a2f6401a921b19be19ec05680ab19c6339430f92ef19ae3dcc2d0830f19a61b043f98f9e815b1a640bd9219024a1fcc9cb8cd2806b1a6401a80ad003a1834055823900f102b634c801d0c1a4ada055c61319c500765ec801d0156017c063867f0c721a640bd848307ae07bc3eb87cf03fe02b479f802b08ca114c952824d1e6606dc20d8f091e6a0acc63c40ad8d321fdc33f86bf0c6210f40ff8465049e15e420040ab803a0f5c0f781af0c72017a00ecbd902f60f5c0f78f3d035e007402f40a7837e0902052c17f213902863fc8098813f48a459e404d9bd636640f88e00805b1fcc04c8026804315dc33640178042005c620802d018e3492016c017188200840168101171100b60168d31004219fc00b8c410d3209ac3fb922917e21af4699860d0c82169c695820f09ba34ba016c021002e310400ec6990069005e01087f70042005c8118d32802f005c692801d229e36a45c4843f1a31007600b8d25003a2c640058bf110b620d46d68d2e803b005c69284a100162fc4010802d17120074699877f10b620d4746804d1a6100765c48bf1004218ac69881af02fa18c401086c11e7a168430f8d2a802f008400b92431631000e001801c813b000c097409b80060f8a04cc0030279025e0018dc2812b000c679409380062c7a048c0031619023e0018b26811b000c59a408980062fe2042c0031a2d020e0018d768103000c59c407f8006353203ec0031a1501d60018d8e80e7000c63740718006358a036c003162d01ae0018d2280d3000c5dc405f8006339a02ec0031915016e0018c9080b3000c64a40578006302202ac00317dd014e0018ca2809f000c5e54049800632aa023c00315e101160018be48087000c6c3403f8006307a01ec0031b1900e60018d54806f000c5974017800634d401b8b89007a19f401c8016807b00fc01e8cec807f00fc6998037171236ec07b885f10ba222c452844b086e323468c828b0726071c3d5811c807b00dc5c48d3100162fc401f8d33007a19e49128cc125b6213480d8da9086e346201fc0031a6a00dc3198b88806f002c5f890d51a6205f401b884d2036390421c8d18806f39e4697400b800600e469a86812452000c01c800b1712)) (q (ReplayFast.packedGroup 4 0x5c006801100360024017908126b201d2004c073002a002423d800100d2001401c802f18e9004600a800908f6001401c800100d202643f9801118ea01ca008c00100d2001401c801501321fcc0084017802a00240028039000201a400e801700e5007600a80050072000403480a7072a00da00bc02f002342040088074802b007c00b4001889e000400d80990fe6001401c8009093a00a401f8f15004d002e00080a10035001621c80090946005421f80690002006c01680990f7e10cc21e8017009211ec0288077116e211c005803f02f64bbc0028de5014607e2005c015002210e4000801b01321f244b28499001210fc03484a3087a0124219801700a222dc423807708f61f543df802d002a087403c868f003a062401e87671206002c01982fb1202018403191fe8067002400d8049073a0ef404d89e71d7e3d9401d8fe88017000400d8439001210fc034843d0092128c219801700a222dc4238079003a00f401680990f9225943ab8015001a039c020800a802b00dc0398693087200242518127013200b4019843f0f7e10f43ea801700d2012423d865f00a208bc03c88b3036e0c6496e84fb041a1a6c054804b035e0052020c09b020d00760bf861302d9004600892c50039004600e8041003e004402280990faa1efc2678434808b) (q (ReplayFast.packedGroup 3 0x24008801f0016007400a8021000e000c0028ae50a12009400f801d0012008400880070016005400180050b661b8c36c87cf0eca00aa001c2210436087c00190690045001e2bb80310026003c572850d0cda1b5436e800705721d9200ac0110062005488880650dbe004c20f85b30009000600d8000802b010c4914003809a000a006c01b001a0052000c035000100960128000805700ac0004029a3be0002013d26d0001008635a8000803f18e4000401d8c62000200dc6970001005e3fb8000802b1af400040118d6e0002006c67f0001002e32180008013190400040058af60082000c00b002a000403480050072) (ReplayFast.packedGroup 1 0x17001a00043e78027000615f42bf8009003a253c00880310f9e07fc014846508d22932001c7cf0012007400180190a1a009c5e4802a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33177 : (runProg 6 (evenMask 217) (s33177,get4 s33177 0) p33177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h16 h56 h63 h80 h92 h99 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s33177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z7575,(R u1 Z3 1)⟩,⟨(R u92 Z594 92),Z4254,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1374,Z5142,Z1374,Z1374⟩,⟨(R u99 Z2220 99),(R (R Z6234 u16 16) u80 80),(R u99 Z2220 99),(R u99 Z2220 99)⟩⟩,⟨⟨Z163,Z3528,Z163,Z163⟩,⟨Z931,(R (R Z4538 u56 56) u120 120),Z931,Z931⟩,⟨(R u29 Z1505 29),Z5330,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6606,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3739,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1082 93),Z4807,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1799 99),(R (R Z5547 u56 56) u120 120),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2550 113),Z7015,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z476,(R (R Z4035 u56 56) u120 120),Z476,Z476⟩,⟨Z1197,(R (R Z4975 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u103 Z2013 103),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2939 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4327,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1400,Z5198,Z1400,Z1400⟩,⟨Z2260,(R (R Z6310 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z188,Z3572,Z188,Z188⟩,⟨Z981,(R (R Z4657 u56 56) u120 120),Z981,Z981⟩,⟨(R u29 Z1556 29),Z5397,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6752,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z345 103),Z3799,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1119,(R (R Z4845 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1837,Z5602,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7088,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z500,Z4099,Z500,Z500⟩,⟨Z1228,(R (R Z5008 u56 56) u120 120),Z1228,Z1228⟩,⟨Z2074,Z5990,Z2074,Z2074⟩,⟨(R u126 Z2989 126),(R (R Z7430 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z745 u16 16),(R (R Z4405 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u92 Z1451 92),(R (R Z5243 u56 56) u120 120),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u124 Z2285 124),Z6378,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z255,Z3632,Z255,Z255⟩,⟨Z1008,(R (R Z4747 u56 56) u120 120),Z1008,Z1008⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5439 u56 56) u120 120),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R Z2486 u80 80),Z6799,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z379 u16 16),Z3848,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1144,Z4906,Z1144,Z1144⟩,⟨Z1857,Z5666,Z1857,Z1857⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7198 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z519,Z4151,Z519,Z519⟩,⟨(R u29 Z1255 29),(R (R Z5069 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,Z6070,Z2157,Z2157⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z7472 u16 16) u80 80),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4474,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1477 29),(R Z5280 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z6462,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z287,Z3708,Z287,Z287⟩,⟨Z1028,Z4777,Z1028,Z1028⟩,⟨Z1725,Z5488,Z1725,Z1725⟩,⟨(R u113 Z2514 113),Z6893,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3886,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1167,(R (R Z4933 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1931,(R Z5719 u102 102),Z1931,Z1931⟩,⟨(R u126 Z2769 126),(R (R Z7306 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z557,Z4207,Z557,Z557⟩,⟨(R Z1328 u28 28),(R Z5106 u102 102),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2183,Z6146,Z2183,Z2183⟩,⟨(R u126 (R Z3207 u125 125) 126),Z7495,(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,Z7748,(R u1 Z11 1)⟩,⟨(R u92 Z601 92),Z4275,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R Z1381 u28 28),Z5152,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u99 Z2235 99),Z6254,(R u99 Z2235 99),(R u99 Z2235 99)⟩⟩,⟨⟨Z167,Z3536,Z167,Z167⟩,⟨Z936,Z4567,Z936,Z936⟩,⟨(R u93 Z1528 93),Z5345,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z6638,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3759,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1096,(R Z4817 u102 102),Z1096,Z1096⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5566,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2554 113),Z7054,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z482,Z4062,Z482,Z482⟩,⟨Z1201,(R (R Z4987 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5838,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7413 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z694 u16 16),Z4350,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1406,Z5210,Z1406,Z1406⟩,⟨(R Z2268 u60 60),(R (R Z6326 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z192,Z3589,Z192,Z192⟩,⟨Z986,(R (R Z4679 u56 56) u120 120),Z986,Z986⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5404 u56 56) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2456,(R (R Z6779 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨Z354,Z3813,Z354,Z354⟩,⟨Z1124,(R (R Z4855 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u99 Z1845 99),Z5612,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7095,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z505,(R (R Z4107 u56 56) u120 120),Z505,Z505⟩,⟨Z1233,(R Z5022 u102 102),Z1233,Z1233⟩,⟨(R u109 Z2110 109),Z6014,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 Z3012 63),(R (R Z7445 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z771 u80 80),Z4423,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5253,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2297 45),Z6394,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z263,Z3639,Z263,Z263⟩,⟨Z1016,Z4756,Z1016,Z1016⟩,⟨(R (R Z1631 u16 16) u28 28),(R (R Z5450 u56 56) u120 120),(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,⟨(R u49 Z2493 49),Z6821,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z385,Z3854,Z385,Z385⟩,⟨Z1148,Z4911,Z1148,Z1148⟩,⟨Z1862,(R (R (R Z5676 u56 56) u102 102) u120 120),Z1862,Z1862⟩,⟨(R Z2677 u120 120),Z7203,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z536,Z4165,Z536,Z536⟩,⟨Z1278,Z5081,Z1278,Z1278⟩,⟨Z2161,Z6086,Z2161,Z2161⟩,⟨(R u124 (R u92 Z3091 92) 124),(R (R Z7478 u16 16) u80 80),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z898,Z4487,Z898,Z898⟩,⟨(R u93 Z1486 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6478,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z296 u102 102),Z3715,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u92 Z1032 92),Z4787,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1736,(R Z5512 u102 102),Z1736,Z1736⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6909,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3978,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1177,Z4946,Z1177,Z1177⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨(R u63 Z2802 63),Z7314,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z562,Z4214,Z562,Z562⟩,⟨(R Z1333 u28 28),Z5115,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2187,Z6170,Z2187,Z2187⟩,⟨(R u63 Z3217 63),Z7509,(R u63 Z3217 63),(R u63 Z3217 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z611 92),(R (R Z4299 u56 56) u120 120),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1385 u28 28),(R Z5160 u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2244,Z6278,Z2244,Z2244⟩⟩,⟨⟨Z180,Z3547,Z180,Z180⟩,⟨Z959,(R Z4599 u102 102),Z959,Z959⟩,⟨(R u93 Z1532 93),Z5358,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z6694,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z334,Z3763,Z334,Z334⟩,⟨Z1108,Z4826,Z1108,Z1108⟩,⟨Z1829,(R (R Z5573 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,Z4075,Z488,Z488⟩,⟨Z1206,Z4996,Z1206,Z1206⟩,⟨Z2043,Z5954,Z2043,Z2043⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7419 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3390,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z715,Z4374,Z715,Z715⟩,⟨(R u92 Z1442 92),Z5215,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u124 Z2274 124),(R (R Z6338 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z992,Z4733,Z992,Z992⟩,⟨(R u93 Z1580 93),(R Z5422 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2460 u16 16),(R (R Z6785 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z360,Z3821,Z360,Z360⟩,⟨Z1133,(R (R Z4864 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u99 Z1849 99),(R (R Z5634 u56 56) u120 120),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7176,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z509,Z4130,Z509,Z509⟩,⟨Z1241,Z5037,Z1241,Z1241⟩,⟨(R u109 Z2122 109),Z6030,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3029 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z88,Z3454,Z88,Z88⟩,⟨Z776,Z4442,Z776,Z776⟩,⟨(R u124 (R u92 Z1459 92) 124),Z5261,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2303 45),Z6418,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z268,Z3672,Z268,Z268⟩,⟨(R u92 Z1020 92),Z4761,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u92 Z1650 92),Z5459,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u49 Z2503 49),Z6842,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z392,Z3866,Z392,Z392⟩,⟨Z1154,Z4916,Z1154,Z1154⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z7224,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z544,(R (R Z4174 u56 56) u120 120),Z544,Z544⟩,⟨(R u93 Z1292 93),Z5090,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,Z6106,Z2171,Z2171⟩,⟨(R u124 Z3095 124),(R (R Z7483 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3498,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z908,(R (R Z4498 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1491 93),Z5313,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6538,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨Z1038,Z4794,Z1038,Z1038⟩,⟨(R (R Z1759 u97 97) u102 102),Z5525,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u49 Z2526 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3994,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1181,Z4955,Z1181,Z1181⟩,⟨Z1948,(R (R Z5743 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u103 Z2832 103),Z7336,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z567,Z4226,Z567,Z567⟩,⟨Z1343,(R (R Z5123 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2193,Z6186,Z2193,Z2193⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7529,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4318,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u92 Z1391 92),(R (R Z5174 u56 56) u120 120),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2251,(R (R Z6294 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z184,Z3566,Z184,Z184⟩,⟨Z968,Z4649,Z968,Z968⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5375,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2412 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3793,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1114,(R (R Z4834 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1833,(R (R Z5594 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2577 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z495,Z4083,Z495,Z495⟩,⟨Z1213,(R Z5003 u102 102),Z1213,Z1213⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5970 u16 16) u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7426 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z721 u80 80),(R Z4386 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5235,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u124 Z2280 124),Z6350,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3617,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z999,Z4740,Z999,Z999⟩,⟨(R u93 Z1591 93),Z5432,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2482,(R (R Z6790 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z369,Z3842,Z369,Z369⟩,⟨Z1138,Z4884,Z1138,Z1138⟩,⟨(R u99 Z1853 99),Z5656,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7192 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z513,Z4142,Z513,Z513⟩,⟨(R Z1251 u120 120),(R (R Z5047 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2150,Z6046,Z2150,Z2150⟩,⟨(R u124 Z3080 124),(R (R Z7464 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4454 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1470 29),(R Z5268 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z6438,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z276,Z3679,Z276,Z276⟩,⟨(R u92 Z1024 92),Z4772,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5474 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6864,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3881,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1161,Z4926,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5710,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2744,(R (R Z7299 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z550,Z4198,Z550,Z550⟩,⟨Z1315,(R (R Z5098 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2177,Z6122,Z2177,Z2177⟩,⟨(R u124 Z3099 124),(R (R Z7488 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨Z159,Z3506,Z159,Z159⟩,⟨Z923,(R Z4519 u102 102),Z923,Z923⟩,⟨(R (R u93 Z1499 93) u125 125),Z5320,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2336 45),Z6554,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z314,Z3733,Z314,Z314⟩,⟨(R u29 Z1051 29),Z4802,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1763 u97 97) u102 102),Z5535,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2530 49),Z6951,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z465,Z4011,Z465,Z465⟩,⟨Z1192,(R (R Z4962 u56 56) u120 120),Z1192,Z1192⟩,⟨(R u103 Z2007 103),(R (R Z5770 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2907 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4234,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1349 92),Z5133,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2212,Z6210,Z2212,Z2212⟩,⟨(R u126 (R u124 Z3303 124) 126),Z7568,(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,Z7576,(R u1 Z4 1)⟩,⟨Z595,Z4258,Z595,Z595⟩,⟨Z1375,Z5143,Z1375,Z1375⟩,⟨(R u99 Z2223 99),Z6238,(R u99 Z2223 99),(R u99 Z2223 99)⟩⟩,⟨⟨Z164,Z3530,Z164,Z164⟩,⟨Z932,(R (R Z4539 u56 56) u120 120),Z932,Z932⟩,⟨(R u29 Z1506 29),Z5334,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6614,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z325 u39 39),Z3741,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1083 93),(R (R Z4809 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1800 99),(R Z5552 u102 102),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2551 113),Z7040,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z477,Z4050,Z477,Z477⟩,⟨Z1198,Z4981,Z1198,Z1198⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5802 u102 102),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R Z2942 u125 125),(R (R Z7409 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3359,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z671,(R Z4334 u102 102),Z671,Z671⟩,⟨Z1401,Z5202,Z1401,Z1401⟩,⟨(R Z2263 u60 60),(R (R Z6318 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z189,Z3574,Z189,Z189⟩,⟨Z983,(R (R Z4658 u56 56) u120 120),Z983,Z983⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5398,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2440,Z6756,Z2440,Z2440⟩⟩,⟨⟨(R u103 Z346 103),Z3800,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1120,Z4849,Z1120,Z1120⟩,⟨Z1838,Z5603,Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z7089,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z502,Z4102,Z502,Z502⟩,⟨Z1229,(R Z5012 u102 102),Z1229,Z1229⟩,⟨(R (R Z2082 u102 102) u120 120),Z5998,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u126 Z2990 126),(R (R Z7431 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),(R (R Z4406 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5247,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u124 Z2287 124),Z6382,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z256,Z3633,Z256,Z256⟩,⟨(R Z1010 u28 28),Z4752,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z1628 u28 28),Z5443,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R Z2487 u80 80),Z6806,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z380,Z3849,Z380,Z380⟩,⟨Z1145,Z4907,Z1145,Z1145⟩,⟨Z1858,(R (R Z5668 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u124 Z2662 124),(R (R Z7199 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z522,(R Z4155 u102 102),Z522,Z522⟩,⟨(R u29 Z1260 29),Z5073,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2158,Z6074,Z2158,Z2158⟩,⟨(R u124 (R u92 Z3088 92) 124),(R (R Z7473 u16 16) u80 80),(R u124 (R u92 Z3088 92) 124),(R u124 (R u92 Z3088 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4475,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5281 u56 56) u102 102) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2319 109),Z6466,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z290,Z3710,Z290,Z290⟩,⟨(R u92 Z1029 92),(R (R Z4780 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1733,(R (R Z5490 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2515 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z406,Z3923,Z406,Z406⟩,⟨Z1169,Z4939,Z1169,Z1169⟩,⟨Z1936,(R Z5720 u102 102),Z1936,Z1936⟩,⟨(R u126 Z2778 126),Z7307,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z559,Z4210,Z559,Z559⟩,⟨(R Z1329 u28 28),Z5109,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2184,Z6154,Z2184,Z2184⟩,⟨(R u126 (R Z3208 u125 125) 126),Z7502,(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,Z7750,(R u1 Z12 1)⟩,⟨(R u92 Z605 92),(R Z4278 u102 102),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1382 u28 28),(R (R Z5153 u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2238,Z6262,Z2238,Z2238⟩⟩,⟨⟨Z174,Z3540,Z174,Z174⟩,⟨Z941,(R (R Z4575 u56 56) u120 120),Z941,Z941⟩,⟨(R u93 Z1529 93),Z5347,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6642,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z331,Z3760,Z331,Z331⟩,⟨Z1101,Z4819,Z1101,Z1101⟩,⟨(R u99 Z1811 99),Z5567,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 Z2555 113),Z7056,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z483,Z4066,Z483,Z483⟩,⟨Z1202,Z4991,Z1202,Z1202⟩,⟨(R u103 Z2027 103),(R (R Z5839 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2970 u60 60),(R (R Z7415 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z695 u16 16),(R (R Z4354 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1412,Z5211,Z1412,Z1412⟩,⟨Z2269,(R (R Z6330 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨Z193,Z3591,Z193,Z193⟩,⟨Z988,(R (R Z4693 u56 56) u120 120),Z988,Z988⟩,⟨(R u29 Z1567 29),(R (R Z5408 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u16 16),(R (R Z6780 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z356,Z3816,Z356,Z356⟩,⟨Z1125,(R Z4859 u102 102),Z1125,Z1125⟩,⟨(R u99 Z1846 99),(R (R Z5613 u56 56) u120 120),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2614 113),Z7110,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z506,Z4122,Z506,Z506⟩,⟨Z1235,(R Z5023 u102 102),Z1235,Z1235⟩,⟨(R u109 Z2115 109),Z6018,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z3018 63),(R (R Z7446 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3439,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z772 u80 80),Z4426,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u92 Z1456 92),(R (R Z5254 u56 56) u120 120),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 Z2298 45),Z6398,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z264,Z3641,Z264,Z264⟩,⟨(R u92 Z1017 92),Z4757,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R Z1632 u16 16) u28 28),(R Z5455 u102 102),(R (R Z1632 u16 16) u28 28),(R (R Z1632 u16 16) u28 28)⟩,⟨(R u49 Z2497 49),Z6822,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z386,Z3855,Z386,Z386⟩,⟨Z1149,(R Z4912 u102 102),Z1149,Z1149⟩,⟨Z1863,Z5687,Z1863,Z1863⟩,⟨Z2681,Z7215,Z2681,Z2681⟩⟩,⟨⟨Z539,Z4167,Z539,Z539⟩,⟨(R u93 Z1281 93),Z5083,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2162,Z6090,Z2162,Z2162⟩,⟨(R u124 Z3092 124),(R (R Z7479 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3493,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z904,Z4494,Z904,Z904⟩,⟨(R u93 Z1487 93),Z5298,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6482,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z297 u102 102),Z3716,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u92 Z1033 92),Z4788,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1737,Z5516,Z1737,Z1737⟩,⟨(R u49 Z2523 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3979,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1178,Z4947,Z1178,Z1178⟩,⟨Z1945,(R (R Z5734 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u63 Z2805 63),Z7316,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z563,Z4215,Z563,Z563⟩,⟨(R u92 Z1335 92),Z5117,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2188,(R (R Z6174 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u63 (R Z3233 u61 61) 63),Z7510,(R u63 (R Z3233 u61 61) 63),(R u63 (R Z3233 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z613 u80 80),Z4313,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1386,(R (R (R Z5161 u56 56) u102 102) u120 120),Z1386,Z1386⟩,⟨Z2246,Z6282,Z2246,Z2246⟩⟩,⟨⟨Z181,Z3550,Z181,Z181⟩,⟨Z960,(R Z4603 u102 102),Z960,Z960⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5359 u56 56) u120 120),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6713,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u103 Z335 103),Z3764,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1111,Z4827,Z1111,Z1111⟩,⟨Z1830,(R (R Z5577 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2574,(R (R Z7074 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z489,Z4078,Z489,Z489⟩,⟨Z1207,Z4997,Z1207,Z1207⟩,⟨Z2045,Z5958,Z2045,Z2045⟩,⟨(R u124 Z2976 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z718 u80 80),Z4378,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5216,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨Z2275,(R (R Z6341 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨(R u1 Z207 1),Z3614,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z993,Z4736,Z993,Z993⟩,⟨(R u93 Z1581 93),Z5426,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2461 u16 16),(R (R Z6786 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z363,Z3823,Z363,Z363⟩,⟨Z1134,(R Z4869 u102 102),Z1134,Z1134⟩,⟨(R u99 Z1850 99),(R (R Z5639 u56 56) u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2628,(R (R Z7188 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z510,Z4134,Z510,Z510⟩,⟨Z1244,(R (R Z5038 u56 56) u120 120),Z1244,Z1244⟩,⟨(R Z2133 u97 97),Z6034,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 Z3033 124),(R (R Z7452 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z830,Z4447,Z830,Z830⟩,⟨(R u92 Z1460 92),Z5262,(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u45 Z2306 45),Z6422,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z269,Z3674,Z269,Z269⟩,⟨Z1021,(R (R Z4764 u56 56) u120 120),Z1021,Z1021⟩,⟨(R Z1656 u80 80),(R (R Z5460 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2505 49),Z6856,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z395,Z3868,Z395,Z395⟩,⟨Z1155,(R (R Z4917 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u45 Z1879 45),(R (R Z5694 u56 56) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),Z7231,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z545,(R (R Z4175 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 Z1293 93),(R Z5093 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2173,(R (R Z6110 u16 16) u80 80),Z2173,Z2173⟩,⟨(R u124 (R u92 Z3096 92) 124),(R (R Z7484 u16 16) u80 80),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨Z920,(R (R Z4499 u56 56) u120 120),Z920,Z920⟩,⟨(R u93 Z1493 93),Z5316,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6541,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z302,Z3724,Z302,Z302⟩,⟨Z1042,(R (R Z4795 u56 56) u120 120),Z1042,Z1042⟩,⟨(R (R Z1760 u97 97) u102 102),Z5527,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u49 Z2527 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z455,Z3997,Z455,Z455⟩,⟨Z1182,(R Z4957 u102 102),Z1182,Z1182⟩,⟨Z1949,(R Z5754 u102 102),Z1949,Z1949⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7398 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z569,Z4227,Z569,Z569⟩,⟨(R u92 Z1344 92),Z5127,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2199,Z6194,Z2199,Z2199⟩,⟨Z3264,Z7546,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4322,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u92 Z1394 92),Z5178,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2253,(R (R Z6298 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z185,Z3568,Z185,Z185⟩,⟨Z969,Z4651,Z969,Z969⟩,⟨Z1553,(R (R Z5378 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6736,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3794,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1116,Z4838,Z1116,Z1116⟩,⟨Z1834,Z5598,Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z496,(R Z4087 u102 102),Z496,Z496⟩,⟨Z1215,Z5005,Z1215,Z1215⟩,⟨(R u103 Z2061 103),Z5974,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7427 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z722,(R Z4387 u102 102),Z722,Z722⟩,⟨(R u92 Z1447 92),Z5237,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2281,Z6354,Z2281,Z2281⟩⟩,⟨⟨(R u65 Z232 65),Z3618,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1001,Z4741,Z1001,Z1001⟩,⟨(R u93 Z1593 93),Z5433,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2483 u80 80),(R (R Z6791 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z372,Z3843,Z372,Z372⟩,⟨Z1140,(R (R Z4885 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u99 Z1854 99),Z5657,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2651 u56 56),(R (R Z7194 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z516,Z4143,Z516,Z516⟩,⟨(R Z1252 u120 120),Z5063,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z7465 u16 16) u80 80),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4455 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1471 29),Z5271,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),Z6442,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z281,Z3689,Z281,Z281⟩,⟨Z1025,Z4773,Z1025,Z1025⟩,⟨Z1712,(R Z5475 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6865,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z402,Z3882,Z402,Z402⟩,⟨Z1164,(R Z4928 u102 102),Z1164,Z1164⟩,⟨(R u109 Z1917 109),Z5712,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7300 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z551,Z4202,Z551,Z551⟩,⟨Z1316,Z5102,Z1316,Z1316⟩,⟨Z2178,Z6130,Z2178,Z2178⟩,⟨(R u126 Z3195 126),Z7489,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z160,Z3508,Z160,Z160⟩,⟨Z926,Z4527,Z926,Z926⟩,⟨(R u29 Z1501 29),Z5322,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6558,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z317,Z3735,Z317,Z317⟩,⟨(R u93 Z1070 93),Z4803,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5536,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2531 49),Z6953,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z471,Z4023,Z471,Z471⟩,⟨Z1193,(R Z4970 u102 102),Z1193,Z1193⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R Z5775 u56 56) u120 120),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u49 Z2908 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4235,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1353,(R (R Z5134 u56 56) u120 120),Z1353,Z1353⟩,⟨(R Z2214 u35 35),Z6218,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u126 Z3306 126),Z7570,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,Z7612,(R u1 Z5 1)⟩,⟨(R u92 Z599 92),Z4270,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1376,(R (R Z5144 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u99 Z2224 99),Z6242,(R u99 Z2224 99),(R u99 Z2224 99)⟩⟩,⟨⟨Z165,Z3531,Z165,Z165⟩,⟨Z933,(R Z4555 u102 102),Z933,Z933⟩,⟨(R u29 Z1508 29),Z5335,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6626,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z328,Z3756,Z328,Z328⟩,⟨Z1091,Z4815,Z1091,Z1091⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5553 u102 102),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2552 113),Z7049,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z478,Z4051,Z478,Z478⟩,⟨Z1199,(R Z4982 u102 102),Z1199,Z1199⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2946,(R (R Z7410 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨(R Z692 u16 16),Z4342,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1403,(R (R Z5204 u56 56) u120 120),Z1403,Z1403⟩,⟨(R Z2266 u60 60),(R (R Z6321 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z190,Z3575,Z190,Z190⟩,⟨Z984,(R (R Z4659 u56 56) u120 120),Z984,Z984⟩,⟨(R u29 Z1564 29),(R (R Z5399 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2447,(R (R Z6764 u16 16) u80 80),Z2447,Z2447⟩⟩,⟨⟨Z347,Z3810,Z347,Z347⟩,⟨Z1121,Z4852,Z1121,Z1121⟩,⟨(R Z1839 u35 35),(R (R Z5604 u56 56) u120 120),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7092,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z503,(R (R Z4105 u56 56) u120 120),Z503,Z503⟩,⟨Z1230,Z5014,Z1230,Z1230⟩,⟨Z2083,Z6002,Z2083,Z2083⟩,⟨(R u126 Z2991 126),(R (R Z7432 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z748 u16 16),(R (R Z4407 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1453 92),Z5248,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u124 Z2288 124),Z6386,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z261,Z3635,Z261,Z261⟩,⟨(R Z1011 u28 28),Z4753,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R Z1629 u16 16) u28 28),(R Z5445 u102 102),(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,⟨(R u49 Z2490 49),Z6810,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z382,Z3850,Z382,Z382⟩,⟨Z1146,Z4909,Z1146,Z1146⟩,⟨Z1859,(R Z5673 u102 102),Z1859,Z1859⟩,⟨(R u124 Z2663 124),(R (R Z7200 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z524,Z4162,Z524,Z524⟩,⟨(R u29 Z1261 29),Z5075,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2159,Z6078,Z2159,Z2159⟩,⟨(R u124 Z3089 124),(R (R Z7475 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3488,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z883,(R Z4478 u102 102),Z883,Z883⟩,⟨(R u93 Z1484 93),Z5292,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6470,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z294,Z3712,Z294,Z294⟩,⟨(R u92 Z1030 92),Z4784,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1734,(R (R Z5495 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2517 113),Z6903,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3959 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1172,Z4942,Z1172,Z1172⟩,⟨Z1937,(R (R (R Z5721 u56 56) u102 102) u120 120),Z1937,Z1937⟩,⟨(R (R Z2783 u102 102) u120 120),Z7308,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z560,Z4211,Z560,Z560⟩,⟨(R Z1330 u28 28),Z5110,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2185,Z6158,Z2185,Z2185⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7505,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,Z7802,(R u1 Z18 1)⟩,⟨Z606,Z4294,Z606,Z606⟩,⟨(R Z1383 u28 28),(R Z5158 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2242,Z6266,Z2242,Z2242⟩⟩,⟨⟨Z178,Z3545,Z178,Z178⟩,⟨Z957,(R Z4594 u102 102),Z957,Z957⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5348 u56 56) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2386 45),Z6658,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z332,Z3761,Z332,Z332⟩,⟨Z1102,Z4821,Z1102,Z1102⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5568 u56 56) u120 120),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2556 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z485,Z4070,Z485,Z485⟩,⟨Z1203,(R Z4993 u102 102),Z1203,Z1203⟩,⟨Z2030,(R (R Z5843 u56 56) u120 120),Z2030,Z2030⟩,⟨(R Z2971 u62 62),(R (R Z7416 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z696,(R (R Z4355 u56 56) u120 120),Z696,Z696⟩,⟨(R u92 Z1440 92),Z5212,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u124 Z2271 124),(R (R Z6333 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z194,Z3594,Z194,Z194⟩,⟨Z989,(R (R Z4694 u56 56) u120 120),Z989,Z989⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5418,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2458 u16 16),(R (R Z6781 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z357,Z3817,Z357,Z357⟩,⟨Z1131,Z4861,Z1131,Z1131⟩,⟨(R u99 Z1847 99),(R Z5618 u102 102),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7116,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z507,Z4123,Z507,Z507⟩,⟨Z1238,(R Z5024 u102 102),Z1238,Z1238⟩,⟨(R u109 Z2116 109),Z6022,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3023 u60 60),(R (R Z7449 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z773 u80 80),(R Z4434 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 (R u92 Z1457 92) 124),Z5258,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u45 Z2299 45),Z6402,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z265,Z3656,Z265,Z265⟩,⟨Z1018,Z4758,Z1018,Z1018⟩,⟨(R u92 Z1637 92),Z5457,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2500 49),Z6823,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z389,Z3857,Z389,Z389⟩,⟨Z1151,Z4914,Z1151,Z1151⟩,⟨Z1864,Z5688,Z1864,Z1864⟩,⟨(R u49 Z2682 49),Z7217,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z542,Z4170,Z542,Z542⟩,⟨(R u93 Z1286 93),(R (R Z5084 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2164,Z6094,Z2164,Z2164⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (R Z7481 u16 16) u80 80),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z906,Z4495,Z906,Z906⟩,⟨(R u93 Z1489 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6486,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z3718,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1034,Z4789,Z1034,Z1034⟩,⟨Z1753,(R (R Z5517 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2524 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3990,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1179,(R (R Z4948 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1946,Z5738,Z1946,Z1946⟩,⟨(R (R Z2810 u39 39) u56 56),Z7317,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z564,(R Z4218 u102 102),Z564,Z564⟩,⟨(R u92 Z1336 92),(R Z5118 u102 102),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨(R u63 (R Z3234 u61 61) 63),Z7511,(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z618,Z4314,Z618,Z618⟩,⟨(R u92 Z1388 92),Z5172,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2247,Z6286,Z2247,Z2247⟩⟩,⟨⟨Z182,Z3559,Z182,Z182⟩,⟨Z962,(R (R (R Z4606 u56 56) u102 102) u120 120),Z962,Z962⟩,⟨(R u93 Z1534 93),Z5368,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z6719,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3765,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1112,Z4831,Z1112,Z1112⟩,⟨Z1831,Z5587,Z1831,Z1831⟩,⟨Z2575,(R (R Z7075 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z491,Z4079,Z491,Z491⟩,⟨Z1209,(R (R Z4998 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2048,Z5962,Z2048,Z2048⟩,⟨(R u126 Z2978 126),(R (R Z7422 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z719 u80 80),Z4382,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u92 Z1444 92),(R (R Z5218 u56 56) u120 120),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u124 Z2276 124),(R (R Z6342 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3615,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z995,Z4738,Z995,Z995⟩,⟨(R u93 Z1582 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2466,(R (R Z6787 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z365,Z3825,Z365,Z365⟩,⟨Z1135,(R Z4871 u102 102),Z1135,Z1135⟩,⟨(R u99 Z1851 99),(R (R Z5643 u56 56) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2644,(R (R Z7189 u16 16) u80 80),Z2644,Z2644⟩⟩,⟨⟨Z511,Z4138,Z511,Z511⟩,⟨(R Z1249 u120 120),Z5042,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2136,Z6038,Z2136,Z2136⟩,⟨(R u124 Z3035 124),(R (R Z7461 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4450,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),Z5263,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2310 45),Z6426,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z270,Z3675,Z270,Z270⟩,⟨Z1022,Z4769,Z1022,Z1022⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5464 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6857,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z398,Z3875,Z398,Z398⟩,⟨Z1158,Z4924,Z1158,Z1158⟩,⟨(R u45 Z1880 45),(R (R Z5698 u56 56) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2731 u125 125),(R (R Z7293 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z547,Z4190,Z547,Z547⟩,⟨Z1304,Z5096,Z1304,Z1304⟩,⟨Z2175,Z6114,Z2175,Z2175⟩,⟨(R u124 (R u92 Z3097 92) 124),(R (R Z7485 u16 16) u80 80),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨Z156,Z3501,Z156,Z156⟩,⟨Z921,Z4515,Z921,Z921⟩,⟨(R u93 Z1494 93),Z5317,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z6542,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z305,Z3726,Z305,Z305⟩,⟨(R u29 Z1044 29),Z4799,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z5528 u56 56) u120 120),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u49 Z2528 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z459,Z3998,Z459,Z459⟩,⟨Z1183,Z4959,Z1183,Z1183⟩,⟨Z1950,(R (R (R Z5757 u56 56) u102 102) u120 120),Z1950,Z1950⟩,⟨(R u49 Z2895 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z574,Z4229,Z574,Z574⟩,⟨(R u92 Z1347 92),(R Z5129 u102 102),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2210 u35 35),Z6202,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u63 Z3274 63),Z7553,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3353,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4325,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u92 Z1395 92),(R (R Z5179 u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2255,(R (R Z6302 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z186,Z3569,Z186,Z186⟩,⟨Z979,Z4654,Z979,Z979⟩,⟨(R u29 Z1554 29),(R Z5385 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6740,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z343,Z3795,Z343,Z343⟩,⟨Z1117,Z4842,Z1117,Z1117⟩,⟨Z1835,(R Z5599 u102 102),Z1835,Z1835⟩,⟨(R u49 Z2586 49),Z7082,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,⟨Z1218,Z5006,Z1218,Z1218⟩,⟨(R u103 Z2063 103),Z5978,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7428 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3422,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z724,Z4394,Z724,Z724⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z5238 u102 102),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨Z2283,Z6362,Z2283,Z2283⟩⟩,⟨⟨Z244,Z3619,Z244,Z244⟩,⟨Z1002,(R Z4742 u102 102),Z1002,Z1002⟩,⟨(R Z1604 u127 127),(R Z5434 u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2484 u80 80),(R (R Z6792 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z374 u16 16),Z3845,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1142,(R (R Z4890 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1855,Z5658,Z1855,Z1855⟩,⟨(R Z2652 u60 60),(R (R Z7195 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z517,Z4146,Z517,Z517⟩,⟨(R Z1253 u120 120),(R Z5064 u102 102),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2152,Z6054,Z2152,Z2152⟩,⟨(R u124 Z3083 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4470,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1473 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6446,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z284,Z3691,Z284,Z284⟩,⟨(R u92 Z1026 92),Z4774,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1723,(R Z5476 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3883,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1165,Z4930,Z1165,Z1165⟩,⟨Z1925,(R (R Z5713 u56 56) u120 120),Z1925,Z1925⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7303 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z555,Z4203,Z555,Z555⟩,⟨Z1325,Z5103,Z1325,Z1325⟩,⟨Z2180,Z6138,Z2180,Z2180⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7491,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨Z161,Z3512,Z161,Z161⟩,⟨Z928,Z4531,Z928,Z928⟩,⟨(R u29 Z1502 29),(R (R Z5323 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6562,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z321,Z3737,Z321,Z321⟩,⟨(R u93 Z1076 93),(R Z4804 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5537,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2532 49),Z6959,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z472,Z4027,Z472,Z472⟩,⟨Z1195,Z4973,Z1195,Z1195⟩,⟨(R u103 (R u99 Z2009 99) 103),(R (R Z5779 u56 56) u120 120),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u113 Z2921 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4238 u56 56) u120 120),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1358,(R Z5139 u102 102),Z1358,Z1358⟩,⟨(R Z2215 u35 35),Z6222,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u124 Z3309 124),Z7571,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3321,Z7651,(R u1 Z8 1)⟩,⟨Z600,Z4274,Z600,Z600⟩,⟨Z1380,Z5150,Z1380,Z1380⟩,⟨(R u99 Z2230 99),Z6246,(R u99 Z2230 99),(R u99 Z2230 99)⟩⟩,⟨⟨Z166,Z3533,Z166,Z166⟩,⟨Z934,Z4563,Z934,Z934⟩,⟨(R u93 Z1527 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6630,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z329,Z3758,Z329,Z329⟩,⟨Z1095,Z4816,Z1095,Z1095⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R (R Z5555 u56 56) u102 102) u120 120),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2553 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z481,Z4055,Z481,Z481⟩,⟨Z1200,Z4984,Z1200,Z1200⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7411 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z693 u16 16),Z4345,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1404,Z5209,Z1404,Z1404⟩,⟨(R Z2267 u60 60),(R (R Z6322 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z191,Z3578,Z191,Z191⟩,⟨Z985,(R (R Z4678 u56 56) u120 120),Z985,Z985⟩,⟨(R u29 Z1565 29),Z5403,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2452,Z6767,Z2452,Z2452⟩⟩,⟨⟨Z353,Z3811,Z353,Z353⟩,⟨Z1122,Z4854,Z1122,Z1122⟩,⟨(R Z1840 u35 35),Z5610,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2605 113),Z7093,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z504,(R (R Z4106 u56 56) u120 120),Z504,Z504⟩,⟨Z1232,(R (R Z5017 u56 56) u120 120),Z1232,Z1232⟩,⟨(R u45 Z2084 45),Z6006,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,(R (R Z7433 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z767,Z4422,Z767,Z767⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5251,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨Z2290,Z6390,Z2290,Z2290⟩⟩,⟨⟨Z262,Z3637,Z262,Z262⟩,⟨(R Z1014 u28 28),Z4755,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1630 u16 16),Z5447,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2492 49),Z6811,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z383,Z3852,Z383,Z383⟩,⟨Z1147,Z4910,Z1147,Z1147⟩,⟨Z1860,(R Z5675 u102 102),Z1860,Z1860⟩,⟨(R u124 Z2668 124),(R (R Z7201 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z531,Z4163,Z531,Z531⟩,⟨(R u29 Z1273 29),Z5078,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2160,Z6082,Z2160,Z2160⟩,⟨(R u124 Z3090 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z894,Z4486,Z894,Z894⟩,⟨(R u93 Z1485 93),Z5293,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6474,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z295 u102 102),Z3713,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1031,Z4785,Z1031,Z1031⟩,⟨Z1735,(R (R Z5499 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z6905,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3974,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1175,Z4945,Z1175,Z1175⟩,⟨Z1940,Z5732,Z1940,Z1940⟩,⟨Z2787,Z7310,Z2787,Z2787⟩⟩,⟨⟨Z561,Z4213,Z561,Z561⟩,⟨Z1332,(R (R Z5111 u56 56) u120 120),Z1332,Z1332⟩,⟨Z2186,Z6162,Z2186,Z2186⟩,⟨(R u63 Z3216 63),Z7506,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z607 92),(R (R Z4298 u56 56) u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1384 u28 28),(R Z5159 u102 102),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2243,Z6270,Z2243,Z2243⟩⟩,⟨⟨Z179,Z3546,Z179,Z179⟩,⟨Z958,(R Z4595 u102 102),Z958,Z958⟩,⟨(R u93 Z1531 93),Z5357,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6666,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u103 Z333 103),Z3762,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1107,(R (R Z4822 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1818,Z5572,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z486,Z4071,Z486,Z486⟩,⟨Z1204,Z4995,Z1204,Z1204⟩,⟨Z2041,(R (R Z5853 u56 56) u120 120),Z2041,Z2041⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7417 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z714,Z4370,Z714,Z714⟩,⟨(R u92 Z1441 92),(R Z5213 u102 102),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2272,(R (R Z6334 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z990,(R (R Z4695 u56 56) u120 120),Z990,Z990⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5420,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2459 u16 16),(R (R Z6783 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z359,Z3818,Z359,Z359⟩,⟨Z1132,Z4863,Z1132,Z1132⟩,⟨(R u99 Z1848 99),(R (R (R Z5621 u56 56) u102 102) u120 120),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2616 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z508,Z4126,Z508,Z508⟩,⟨Z1239,(R (R (R Z5025 u56 56) u102 102) u120 120),Z1239,Z1239⟩,⟨(R u109 Z2121 109),Z6026,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3028 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨Z87,Z3452,Z87,Z87⟩,⟨(R Z774 u80 80),(R Z4435 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z5259 u102 102),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2302 45),Z6410,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z267,Z3671,Z267,Z267⟩,⟨Z1019,(R Z4759 u102 102),Z1019,Z1019⟩,⟨Z1641,Z5458,Z1641,Z1641⟩,⟨(R u49 Z2502 49),Z6841,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,⟨Z1152,Z4915,Z1152,Z1152⟩,⟨Z1870,(R (R Z5689 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u113 Z2708 113),Z7220,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z543,Z4171,Z543,Z543⟩,⟨(R u93 Z1287 93),Z5089,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,Z6102,Z2166,Z2166⟩,⟨(R u124 (R u92 Z3094 92) 124),(R (R Z7482 u16 16) u80 80),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3496,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z907,(R (R Z4497 u56 56) u120 120),Z907,Z907⟩,⟨(R u93 Z1490 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6490,Z2329,Z2329⟩⟩,⟨⟨(R Z299 u102 102),Z3719,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u92 Z1035 92),(R Z4790 u102 102),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1758,Z5521,Z1758,Z1758⟩,⟨(R u49 Z2525 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3991,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1180,Z4954,Z1180,Z1180⟩,⟨Z1947,(R (R Z5739 u56 56) u120 120),Z1947,Z1947⟩,⟨(R u103 Z2829 103),Z7320,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z565,(R Z4219 u102 102),Z565,Z565⟩,⟨Z1342,Z5122,Z1342,Z1342⟩,⟨Z2192,Z6182,Z2192,Z2192⟩,⟨(R u63 (R Z3235 u61 61) 63),Z7527,(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4315,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u92 Z1389 92),Z5173,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2249,(R (R Z6293 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z183,Z3564,Z183,Z183⟩,⟨Z967,(R (R (R Z4607 u56 56) u102 102) u120 120),Z967,Z967⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5369 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6723,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z340,Z3773,Z340,Z340⟩,⟨Z1113,Z4833,Z1113,Z1113⟩,⟨Z1832,Z5593,Z1832,Z1832⟩,⟨(R u49 Z2576 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z492,Z4082,Z492,Z492⟩,⟨Z1212,Z5002,Z1212,Z1212⟩,⟨(R (R Z2053 u39 39) u56 56),Z5966,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u126 Z2979 126),(R (R Z7424 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z720 u80 80),(R Z4385 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u92 Z1445 92),(R (R Z5231 u56 56) u120 120),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u124 Z2278 124),(R (R Z6346 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z996,Z4739,Z996,Z996⟩,⟨(R u93 Z1590 93),Z5431,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2472,(R (R Z6789 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z366,Z3830,Z366,Z366⟩,⟨Z1137,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1137,Z1137⟩,⟨(R u99 Z1852 99),(R Z5654 u102 102),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7190 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,⟨(R Z1250 u120 120),(R (R Z5043 u56 56) u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2140,(R (R Z6042 u16 16) u80 80),Z2140,Z2140⟩,⟨(R u124 Z3079 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4451,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1469 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6434,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z275,Z3677,Z275,Z275⟩,⟨(R u92 Z1023 92),Z4771,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5469 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6863,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3880,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1160,Z4925,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5708 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,(R (R Z7295 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z548,Z4194,Z548,Z548⟩,⟨Z1307,Z5097,Z1307,Z1307⟩,⟨Z2176,Z6118,Z2176,Z2176⟩,⟨(R u124 (R u92 Z3098 92) 124),(R (R Z7486 u16 16) u80 80),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨Z158,Z3505,Z158,Z158⟩,⟨Z922,(R Z4518 u102 102),Z922,Z922⟩,⟨(R u93 Z1496 93),(R Z5318 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z6546,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z308,Z3729,Z308,Z308⟩,⟨(R u29 Z1050 29),Z4800,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1762 u97 97),(R Z5533 u102 102),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2529 49),Z6949,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z460,Z4007,Z460,Z460⟩,⟨Z1187,Z4960,Z1187,Z1187⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5769,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u49 Z2902 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z580,Z4231,Z580,Z580⟩,⟨(R u92 Z1348 92),Z5131,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2211 u35 35),Z6206,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u126 (R u124 Z3302 124) 126),Z7555,(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3355,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4326,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u92 Z1396 92),(R (R Z5183 u56 56) u120 120),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨Z2257,(R (R Z6309 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨Z187,Z3570,Z187,Z187⟩,⟨Z980,Z4655,Z980,Z980⟩,⟨(R u29 Z1555 29),(R (R (R Z5386 u56 56) u102 102) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3797,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1118,Z4844,Z1118,Z1118⟩,⟨Z1836,Z5601,Z1836,Z1836⟩,⟨(R u49 Z2588 49),Z7085,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z498,Z4095,Z498,Z498⟩,⟨(R Z1224 u56 56),Z5007,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u103 Z2065 103),Z5982,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z2988 124),(R (R Z7429 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z741,Z4402,Z741,Z741⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5240,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u124 Z2284 124),Z6374,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z1005,Z4744,Z1005,Z1005⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨(R Z2485 u80 80),Z6794,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z377 u16 16),Z3847,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1143,(R (R Z4894 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1856,(R (R Z5659 u56 56) u120 120),Z1856,Z1856⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7196 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z518,Z4147,Z518,Z518⟩,⟨Z1254,Z5068,Z1254,Z1254⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (R Z7467 u16 16) u80 80),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4471,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1475 29),(R Z5278 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z6454,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z285,Z3707,Z285,Z285⟩,⟨Z1027,(R Z4775 u102 102),Z1027,Z1027⟩,⟨Z1724,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1724,Z1724⟩,⟨(R u113 Z2512 113),Z6889,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3885,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1166,Z4932,Z1166,Z1166⟩,⟨Z1928,(R Z5718 u102 102),Z1928,Z1928⟩,⟨(R Z2757 u56 56),(R (R Z7305 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z556,Z4206,Z556,Z556⟩,⟨Z1327,Z5104,Z1327,Z1327⟩,⟨Z2182,Z6142,Z2182,Z2182⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7494,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨Z162,Z3527,Z162,Z162⟩,⟨Z930,Z4535,Z930,Z930⟩,⟨(R u29 Z1503 29),Z5329,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6602,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z322 u39 39),Z3738,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1077 93),Z4806,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z5538 u56 56) u120 120),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2549 113),Z6974,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z475,(R (R Z4034 u56 56) u120 120),Z475,Z475⟩,⟨Z1196,Z4974,Z1196,Z1196⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z5797 u102 102),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u113 Z2928 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,(R (R Z4239 u56 56) u120 120),Z593,Z593⟩,⟨Z1360,Z5141,Z1360,Z1360⟩,⟨(R u99 Z2217 99),Z6226,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3317,Z7572,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33177 ok33177)
