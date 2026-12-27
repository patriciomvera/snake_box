import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 138552156323916) (lf 11745419399) (lf 11745419399)) (node (lf 57729259970569) (lf 1071957876786708536) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 129755660517446) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907719) (lf 3359063) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971407) (lf 7084369475098456277038) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 1130537662861443182) (lf 48933972254741) (lf 48933972254741)) (lf 9298240007368015970476)) (node (node (lf 711647915559436422) (lf 3506559) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638307581975) (lf 1130504670667014152) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 82472901722126) (lf 53332287332425) (lf 53332287332425)) (lf 1135041812513980596)) (node (node (lf 963857191810515078) (lf 117658348077086) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091037) (lf 1130512368053829652) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 9445705833427346587684) (lf 778327) (lf 778327)) (lf 70927023743073))) (node (node (node (lf 1409359877) (lf 3522863) (lf 1409359877) (lf 1409359877)) (node (lf 15637880969) (lf 138554572243056) (lf 15637880969) (lf 15637880969)) (node (lf 1044945627757707400) (lf 1098986071620747332) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040712) (lf 129757942218856) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446929) (lf 123156980039726) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704738771093) (lf 90169080578056) (lf 134704738771093) (lf 134704738771093)) (lf 132507192058031)) (node (node (lf 79724190736521) (lf 139647641436176) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 698140415009931276) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 134149948997646) (lf 778315) (lf 778315)) (lf 1144050111280365782)) (node (node (lf 121506572181645) (lf 138550008840236) (lf 121506572181645) (lf 121506572181645)) (node (lf 8657575993) (lf 891802896575283236) (lf 8657575993) (lf 8657575993)) (node (lf 141302345474265) (lf 9445804913718660546598) (lf 141302345474265) (lf 141302345474265)) (lf 141304224686273))) (node (node (node (lf 11074183301) (lf 3473723) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 6420241643651337650206) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1107994370387132486) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742795) (lf 9445831962804215513176) (lf 7315742795) (lf 7315742795))) (node (node (lf 95117487743109) (lf 3195245) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412517) (lf 117660629778496) (lf 64324987412517) (lf 64324987412517)) (node (lf 65427317907527) (lf 134149546344456) (lf 65427317907527) (lf 65427317907527)) (lf 70926084186161)) (node (node (lf 46732801122323) (lf 7896071233846752313360) (lf 46732801122323) (lf 46732801122323)) (node (lf 1007659) (lf 1130533258238197772) (lf 1007659) (lf 1007659)) (node (lf 2056403) (lf 9445777882225291624468) (lf 2056403) (lf 2056403)) (lf 114852675792889672658419804)) (node (node (lf 2080612369) (lf 116560312827956) (lf 2080612369) (lf 2080612369)) (node (lf 125907840344261) (lf 1130512369261789222) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 17180917808) (lf 1990887) (lf 1990887)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 7527082324569524437036) (lf 130304812884109) (lf 130304812884109)) (node (lf 1504262754990080014) (lf 17181139072) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 139104396091627)) (node (node (lf 25840603766799) (lf 3342711) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 9372026971011221946454) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 1152998479011119116) (lf 135804250415255) (lf 135804250415255)) (lf 16577880275)) (node (node (lf 954862087519248516) (lf 112160655638556) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389140541) (lf 882790748645785614) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 828752495148138532) (lf 15101305045) (lf 15101305045)) (lf 115457138711704186634747998)) (node (node (lf 1315106070263537668) (lf 112163071557696) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12027736550504451858438) (lf 138001997414448) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241477) (lf 140749837434936) (lf 15638241477) (lf 15638241477)) (lf 3277077)))) (node (node (node (node (lf 155655) (lf 3227943) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 1736788) (lf 15503515783) (lf 15503515783)) (node (lf 119310502125765) (lf 1153059505665212472) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 140750776959046) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499205) (lf 3490135) (lf 110510650499205) (lf 110510650499205)) (node (lf 130853629149326) (lf 9371765740242601426990) (lf 130853629149326) (lf 130853629149326)) (node (lf 102762089264516544363790356) (lf 1108019659154571380) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 69826572574827)) (node (node (lf 783713206178758790) (lf 86871082516496) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957927) (lf 16845438984) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 9529851918) (lf 123709622509781) (lf 123709622509781)) (lf 2023543)) (node (node (lf 7896026205551422750854) (lf 138549069316126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 1071941933398343700) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 101166210285606) (lf 8523603999) (lf 8523603999)) (lf 70926889525313))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 127555698213000) (lf 139654889193596) (lf 127555698213000) (lf 127555698213000)) (node (lf 630859) (lf 1153029267149291588) (lf 630859) (lf 630859)) (node (lf 1621357445551800392) (lf 140753058660456) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 42334217707533) (lf 3490145) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124835161333678096) (lf 116560312827956) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8117540287063797563540) (lf 972852292208689160) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9372026984762366017710)) (node (node (lf 9731948684) (lf 7379409277394614468624) (lf 9731948684) (lf 9731948684)) (node (lf 171527639580724) (lf 747682759690207244) (lf 171527639580724) (lf 171527639580724)) (node (lf 614427) (lf 9445777878926756741134) (lf 614427) (lf 614427)) (lf 1144050110474928310)) (node (node (lf 990878240020267148) (lf 109962840309806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953551032) (lf 11006861348) (lf 12953551032) (lf 12953551032)) (node (lf 140752589668572) (lf 1062950674377408560) (lf 140752589668572) (lf 140752589668572)) (lf 1157564759124345024))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 98966650126366) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 16846094424) (lf 990904631520952460) (lf 990904631520952460)) (lf 16040943819)) (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 139650862661696) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 78074720927756) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 132507192107241)) (node (node (lf 99516339626131) (lf 117657408552976) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 1130537656284774412) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 10066722838) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 114852565098911132447113276)) (node (node (lf 6509813777) (lf 138550545711156) (lf 6509813777) (lf 6509813777)) (node (lf 125908377247941) (lf 1130522264866586662) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 1153051255569743920) (lf 7315726437) (lf 7315726437)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3375437) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674252) (lf 9371756731943835041836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 1071975468972752984) (lf 14430150867) (lf 14430150867)) (lf 130307900154029)) (node (node (lf 2080497675) (lf 3375485) (lf 2080497675) (lf 2080497675)) (node (lf 9002857885867424759972) (lf 138554572243056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 107761535320076) (lf 122609976533143) (lf 122609976533143)) (lf 2007157)) (node (node (lf 10256632915856606773254) (lf 131951865233436) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094009373) (lf 16845488142) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 8707691955289546227748) (lf 14832804045) (lf 14832804045)) (lf 141304358953199)) (node (node (lf 12148056197) (lf 131954281152576) (lf 12148056197) (lf 12148056197)) (node (lf 126457260597382) (lf 138004279394352) (lf 126457260597382) (lf 126457260597382)) (node (lf 15906676901) (lf 7969885260326791331908) (lf 15906676901) (lf 15906676901)) (lf 3391773)))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 1138821) (lf 1138821)) (node (lf 11208532105) (lf 131955757547606) (lf 11208532105) (lf 11208532105)) (node (lf 119310502125705) (lf 16845930564) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 9445804931310846591046) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 3293529) (lf 1138699) (lf 1138699)) (node (lf 26941189365777) (lf 105564793733166) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704738771155) (lf 1153056754939986038) (lf 134704738771155) (lf 134704738771155)) (lf 7584210991)) (node (node (lf 26939175854093) (lf 100065222246416) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669463) (lf 1098963530357309448) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687700) (lf 107761669537806) (lf 123159866687700) (lf 123159866687700)) (lf 13798732086116386390070)) (node (node (lf 1286299) (lf 100067101294636) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 1130511268676403222) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 118758396592166) (lf 17114587351) (lf 17114587351)) (lf 14167680482237615964224))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 7181000715) (lf 8855301932278463594524) (lf 7181000715) (lf 7181000715)) (node (lf 1679437) (lf 972886381565771846) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 140753327095916) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017453136398098436) (lf 3309923) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12148170899) (lf 105565330604086) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 7969876220142187741192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1144045712696983726)) (node (node (lf 1543675923) (lf 7527046280379342618640) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 882790748511567884) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 107762072190996) (lf 1810635) (lf 1810635)) (lf 1007731)) (node (node (lf 1302559) (lf 131953073193006) (lf 1302559) (lf 1302559)) (node (lf 17181450424) (lf 1130533259848810532) (lf 17181450424) (lf 17181450424)) (node (lf 942181) (lf 1062958370958917680) (lf 942181) (lf 942181)) (lf 1157563658807279808))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 138549069316126) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097415308) (lf 16846258284) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 62129722712109)) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 139651399532616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 82472767504396) (lf 119311441748167) (lf 119311441748167)) (lf 132507124990184)) (node (node (lf 117108525670533) (lf 139647641436176) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056371) (lf 698139315632504846) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 108861718052886) (lf 8389402717) (lf 8389402717)) (lf 139104664527037)) (node (node (lf 6510092317) (lf 112162400469046) (lf 6510092317) (lf 6510092317)) (node (lf 1026932878649892996) (lf 1071947981182058534) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852630117) (lf 108863999754296) (lf 7852630117) (lf 7852630117)) (lf 3260681))) (node (node (node (lf 7305658333200028598407) (lf 3539277) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637904994343) (lf 109962706092076) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 1071984265065775208) (lf 14430134419) (lf 14430134419)) (lf 139104396091597)) (node (node (lf 87420906365067) (lf 3473789) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424645268) (lf 130852286586990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 118756651761676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13724936101522781798452)) (node (node (lf 10256777044239291965446) (lf 94568603549726) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559213) (lf 1107970730014720014) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 9445624768634053771300) (lf 14832738461) (lf 14832738461)) (lf 1153061709118619886)) (node (node (lf 1026919682631049348) (lf 117661166649416) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964805) (lf 138005219033136) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 129755526299716) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359007)))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 1204363) (lf 1204363)) (node (lf 15637733513) (lf 131956428636256) (lf 15637733513) (lf 15637733513)) (node (lf 128106595131529) (lf 1130531062973005892) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 130856380121176) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3440987) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688721) (lf 8855392014166615818286) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007239381) (lf 81372987424776) (lf 134705007239381) (lf 134705007239381)) (lf 110621361578709332567834670)) (node (node (lf 1140957193) (lf 123154966773776) (lf 1140957193) (lf 1140957193)) (node (lf 828762948696850582) (lf 1153059502443986952) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 778333) (lf 118756785979406) (lf 778333) (lf 778333)) (lf 140204310421687)) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (node (lf 35738222010417) (lf 1044920335768289302) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843297) (lf 134151559610406) (lf 1843297) (lf 1843297)) (lf 141304358904033))) (node (node (node (lf 13221568645) (lf 3277113) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 116558702215196) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 1071965573368102982) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175145161) (lf 135256305746036) (lf 16175145161) (lf 16175145161))) (node (node (lf 95118293049483) (lf 3228009) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308920467) (lf 138550679928886) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 118756383326216) (lf 48934106488855) (lf 48934106488855)) (lf 62129856913457)) (node (node (lf 12013723795) (lf 7379481334988652527632) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 16845471756) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 129752305074196) (lf 1827019) (lf 1827019)) (lf 2056435)) (node (node (lf 87421510402190) (lf 100067638165556) (lf 87421510402190) (lf 87421510402190)) (node (lf 11953940561512800755716) (lf 828753601303609382) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892581) (lf 15838576688) (lf 1892581) (lf 1892581)) (lf 3219847))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125925) (lf 7379481350381815316524) (lf 130303739125925) (lf 130303739125925)) (node (lf 1504262754990112838) (lf 16846323828) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 68726792233005)) (node (node (lf 7527046286980976582794) (lf 3162487) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702322573461) (lf 138552156323916) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653084887) (lf 9445480640251838119948) (lf 135804653084887) (lf 135804653084887)) (lf 1990771)) (node (node (lf 954848892909928580) (lf 98966515908636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126003272882405530) (lf 1130494775464869902) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6241820701) (lf 135249997512726) (lf 6241820701) (lf 6241820701)) (lf 9445872513899808129212)) (node (node (lf 1297089473536049168) (lf 1490998) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 5839069255) (lf 1130538757541249062) (lf 5839069255) (lf 5839069255)) (node (lf 7852564517) (lf 129754720993336) (lf 7852564517) (lf 7852564517)) (lf 3244301))) (node (node (node (lf 9740205138888510980100) (lf 3457359) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049777679) (lf 117659287601196) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972369477) (lf 1130538761970434152) (lf 48933972369477) (lf 48933972369477)) (lf 139104127393965)) (node (node (lf 96217938927759) (lf 3383707) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772698647) (lf 738675560167014408) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 134149814779916) (lf 1777753) (lf 1777753)) (lf 139104664461525)) (node (node (lf 100615985488007) (lf 105563719991326) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 1130494775867523092) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 130852890460196) (lf 6510338135) (lf 6510338135)) (lf 2105473)) (node (node (lf 1324114368627269638) (lf 116561923440716) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 48933166964745) (lf 12349300792) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 140750642741316) (lf 7047274567) (lf 7047274567)) (lf 3178789))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 139651667968076) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745161) (lf 1130534360702631992) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 130855172161606) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499207) (lf 3408215) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384938639) (lf 7379517380278345973806) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 1108016360619688046) (lf 64327403610133) (lf 64327403610133)) (lf 9298226494919463764140)) (node (node (lf 783705509597364358) (lf 3539327) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633159703) (lf 882790748243132424) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549287205854937160) (lf 90169483231246) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 1135041812513849524)) (node (node (lf 963870386419851410) (lf 123155906297886) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592311) (lf 10403086356) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 9445777891021384646692) (lf 8523604055) (lf 8523604055)) (lf 70927023743041))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 101166211170440) (lf 139654083887216) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044953874296258696) (lf 1130537660042870852) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1621357445551800420) (lf 130857453863016) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215908654132681342992) (lf 105565196386356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 7305658325498614562824) (lf 121510330671253) (lf 121510330671253)) (lf 140203907735727)) (node (node (lf 79724123619464) (lf 6346382602065745772560) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558581) (lf 1130485979237498892) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 135249460641806) (lf 778267) (lf 778267)) (lf 1144050111280365750)) (node (node (lf 121508719730837) (lf 139649520484396) (lf 121508719730837) (lf 121508719730837)) (node (lf 8657575985) (lf 1130512369127571492) (lf 8657575985) (lf 8657575985)) (node (lf 1153045214564942040) (lf 891813885987192880) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 141304224555201))) (node (node (node (lf 13221666949) (lf 3506491) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8264916051025648255006) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 1130538759688732742) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 9445840970003470270552) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 3244397) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412501) (lf 9371909865326282195008) (lf 64324987412501) (lf 64324987412501)) (node (lf 52232641372183) (lf 135249057988616) (lf 52232641372183) (lf 52232641372183)) (lf 70926084153393)) (node (node (lf 46732801187861) (lf 8855301925681393827856) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 1071941932861472780) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 90170020102166) (lf 1728667) (lf 1728667)) (lf 114852675792889672658419772)) (node (node (lf 4362330141) (lf 117659824472116) (lf 4362330141) (lf 4362330141)) (node (lf 112713432342661) (lf 11141341222) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1108004263508508720) (lf 1990891) (lf 1990891)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 846771849111306380) (lf 7822230229749414133804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920488879004368910) (lf 17181925504) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 132507057873101)) (node (node (lf 2080514063) (lf 3449251) (lf 2080514063) (lf 2080514063)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 7305739392490930634764) (lf 135804116164807) (lf 135804116164807)) (lf 16577880243)) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1130511268139532302) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 891802890870849572) (lf 15101305037) (lf 15101305037)) (lf 115457138711704186634616894)) (node (node (lf 12148121765) (lf 116561118134336) (lf 12148121765) (lf 12148121765)) (node (lf 127008023060679) (lf 1269808) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 9076770962947600744504) (lf 15638241445) (lf 15638241445)) (lf 3162391)))) (node (node (node (node (lf 155659) (lf 3260711) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 891820488761327684) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 8560262136579375169606) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3178841) (lf 13490004101) (lf 13490004101)) (node (lf 130853629116558) (lf 7527136368864564609070) (lf 130853629116558) (lf 130853629116558)) (node (lf 102762974726248130400632852) (lf 1130538762775740532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7584211051)) (node (node (lf 1187857) (lf 94567664025616) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 1130531058946473992) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 972855590743572494) (lf 123709622509769) (lf 123709622509769)) (lf 65428660084791)) (node (node (lf 1269787) (lf 139648580960286) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 1130538756333289492) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 107763280150566) (lf 15101321431) (lf 15101321431)) (lf 70926889394241))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 127555698196616) (lf 86871887822876) (lf 127555698196616) (lf 127555698196616)) (node (lf 15772262603) (lf 1153059506470518852) (lf 15772262603) (lf 15772262603)) (node (lf 1621357445551784008) (lf 130857722298476) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333661712) (lf 131953475846196) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9003002018649834406036) (lf 101164197019656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1080995317913796782)) (node (node (lf 9731948680) (lf 6420241635954756255760) (lf 9731948680) (lf 9731948680)) (node (lf 171528109367350) (lf 1130494775330652172) (lf 171528109367350) (lf 171528109367350)) (node (lf 104576584825608356753915930) (lf 9445804900524521013262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372058511608756486326)) (node (node (lf 990895282651873428) (lf 112161863598126) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441906360) (lf 16845668388) (lf 140750441906360) (lf 140750441906360)) (node (lf 140752589668568) (lf 13153894448) (lf 140752589668568) (lf 140752589668568)) (lf 1157564759124213952))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416805) (lf 112160789856286) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062962225558880396) (lf 15570526312) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16040943787)) (node (node (lf 95118293049477) (lf 3375473) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 112163608428616) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 8707502790911056789516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303419363565)) (node (node (lf 117108525670547) (lf 123154966773776) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 1107970729880502284) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 101165136543766) (lf 1810525) (lf 1810525)) (lf 141304224719085)) (node (node (lf 6510092319) (lf 139650057355316) (lf 6510092319) (lf 6510092319)) (node (lf 117111747289221) (lf 1044926383417786406) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 1153052355081388080) (lf 7852597349) (lf 7852597349)) (lf 3178761))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763625100) (lf 8855301941074556616748) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309199059) (lf 1130534362850115672) (lf 16309199059) (lf 16309199059)) (lf 139104396091621)) (node (node (lf 2080497671) (lf 3391869) (lf 2080497671) (lf 2080497671)) (node (lf 9002857885867424759956) (lf 139654083887216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 108861046964236) (lf 135804116066455) (lf 135804116066455)) (lf 68727329300533)) (node (node (lf 10256777031044682629126) (lf 1277980) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107757) (lf 972862741193359374) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 107763145932836) (lf 16980353237) (lf 16980353237)) (lf 141304358887647)) (node (node (lf 15369281669) (lf 1572928) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575462789254) (lf 138004547862576) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443547845) (lf 8560181070686570725444) (lf 16443547845) (lf 16443547845)) (lf 3473693)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 15637733541) (lf 1753174) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147913) (lf 972885282054144068) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 9445831952908610863174) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3342681) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 9371810776238875213870) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530389) (lf 76974940848136) (lf 119311307530389) (lf 119311307530389)) (lf 7449960495)) (node (node (lf 1140973577) (lf 105562780467216) (lf 1140973577) (lf 1140973577)) (node (lf 100617327796375) (lf 1107970729612066824) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374647496) (lf 108861181181966) (lf 119311374647496) (lf 119311374647496)) (lf 13798700558169410289718)) (node (node (lf 1302683) (lf 105564659515436) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 891797948437413910) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 127554489745446) (lf 14967038111) (lf 14967038111)) (lf 141304359002353))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783114616842) (lf 105563585773596) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 59928551661581) (lf 1130522267014070342) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 134156391448686) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321394720907) (lf 3342691) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308936883) (lf 9371810780636921724982) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 8560172030501967134728) (lf 1761367) (lf 1761367)) (lf 1974385)) (node (node (lf 10134659219) (lf 8855211853688846254096) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 1130511268005314572) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 108861583835156) (lf 2056413) (lf 2056413)) (lf 1007723)) (node (node (lf 2080563215) (lf 1425454) (lf 2080563215) (lf 2080563215)) (node (lf 1613893) (lf 1071946881670430756) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1153030364848504880) (lf 876647) (lf 876647)) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 139648580960286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449698375) (lf 15973179502) (lf 7449698375) (lf 7449698375)) (lf 68727060930637)) (node (node (lf 6346382602072256233604) (lf 3195253) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740197) (lf 116561923440716) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 6789140486433576091660) (lf 135804250415315) (lf 135804250415315)) (lf 140753663541484)) (node (node (lf 117110136348821) (lf 86871887822876) (lf 117110136348821) (lf 117110136348821)) (node (lf 1400987) (lf 698140415144149006) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 118757322850326) (lf 6510321693) (lf 6510321693)) (lf 9445872513900345131228)) (node (node (lf 6510092305) (lf 117659958689846) (lf 6510092305) (lf 6510092305)) (node (lf 1026937276696404100) (lf 1130534359494672422) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315693637) (lf 9445624779629170049080) (lf 7315693637) (lf 7315693637)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 9371846803936382615596) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309182611) (lf 1130534363923857512) (lf 16309182611) (lf 16309182611)) (lf 139104396091565)) (node (node (lf 96216999387275) (lf 3506557) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 698134917183275016) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 127552744914956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13724904574675183108148)) (node (node (lf 100615985488019) (lf 95668115193886) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 1130538755930636302) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 118758262374436) (lf 16980353181) (lf 16980353181)) (lf 1153061709118619870)) (node (node (lf 1368103) (lf 1638472) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1130511270958104632) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 130855037943876) (lf 1892455) (lf 1892455)) (lf 3490079)))) (node (node (node (node (lf 80273610948740) (lf 3408175) (lf 80273610948740) (lf 80273610948740)) (node (lf 12416491657) (lf 1835104) (lf 12416491657) (lf 12416491657)) (node (lf 128107668906121) (lf 1130533261996294212) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 134154915053656) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3473755) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605713) (lf 8855401021365870575662) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237781) (lf 6124994647185017716744) (lf 121510599237781) (lf 121510599237781)) (lf 140203907735787)) (node (node (lf 26939175837705) (lf 131951059927056) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107986675685277862) (lf 698136016963354636) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 761931) (lf 127552879132686) (lf 761931) (lf 761931)) (lf 140204310323415)) (node (node (lf 1946329101) (lf 117659287601196) (lf 1946329101) (lf 1946329101)) (node (lf 70922862567473) (lf 1130531059885998102) (lf 70922862567473) (lf 70922862567473)) (node (lf 8657838169) (lf 135251071254566) (lf 8657838169) (lf 8657838169)) (lf 141304358904001))) (node (node (node (lf 10000375941) (lf 3309881) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 117658213859356) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 1130534361642156102) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992019110461640) (lf 140753863966836) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093899) (lf 3260777) (lf 112710479093899) (lf 112710479093899)) (node (lf 1089971177462849682) (lf 139650191573046) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254295) (lf 127552476479496) (lf 65426915254295) (lf 65426915254295)) (lf 70926084202545)) (node (node (lf 14161207443) (lf 8855220860888101011472) (lf 14161207443) (lf 14161207443)) (node (lf 499763) (lf 972862741059141644) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 135249863294996) (lf 2056415) (lf 2056415)) (lf 2056427)) (node (node (lf 122056462254230) (lf 105565196386356) (lf 122056462254230) (lf 122056462254230)) (node (lf 11953940565910847266820) (lf 1130504672680280102) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1925349) (lf 15972810800) (lf 1925349) (lf 1925349)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125901) (lf 7527055302971760164908) (lf 130303739125901) (lf 130303739125901)) (node (lf 1504253957554880526) (lf 16509747227) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 110016824881924623630630988)) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 139651667968076) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 828739301008605196) (lf 122610110881943) (lf 122610110881943)) (lf 7986913395)) (node (node (lf 954862087519248530) (lf 100066027552796) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548349) (lf 85221681004558) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 140747555733526) (lf 8389369933) (lf 8389369933)) (lf 9335178535360133824700)) (node (node (lf 1315079681447600132) (lf 138550679928886) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 6912811079) (lf 1153012774474874918) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 130854232637496) (lf 6778560549) (lf 6778560549)) (lf 3162383))) (node (node (node (lf 1188989884648439812) (lf 3539279) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 91277957943850287122169870) (lf 131952938975276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158341) (lf 1130534364192292972) (lf 64327135158341) (lf 64327135158341)) (lf 9298240007368016167116)) (node (node (lf 96217938911371) (lf 3408255) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508519) (lf 1130494775062216712) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 135249326424076) (lf 53332287348821) (lf 53332287348821)) (lf 139104664461493)) (node (node (lf 118208171532423) (lf 109961766567966) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 882790749048438804) (lf 16980091061) (lf 16980091061)) (node (lf 794719) (lf 134151425392676) (lf 794719) (lf 794719)) (lf 70927023841393)) (node (node (lf 1324114369164140550) (lf 117661435084876) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 57729259986953) (lf 16845832248) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 8560262135479863541828) (lf 7047274535) (lf 7047274535)) (lf 3195173))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 12282290311) (lf 117661971955796) (lf 12282290311) (lf 12282290311)) (node (lf 12101532526851584983048) (lf 1130538758749208632) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7986798631) (lf 134153707094086) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004103) (lf 3424599) (lf 13490004103) (lf 13490004103)) (node (lf 96218677297294) (lf 8855256906177794457646) (lf 96218677297294) (lf 96218677297294)) (node (lf 51132995510293) (lf 1130538762373087342) (lf 51132995510293) (lf 51132995510293)) (lf 9298240007367613317292)) (node (node (lf 783713206245908618) (lf 3342721) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93696104730989123407855638) (lf 891797947497889800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346977352) (lf 91268994875406) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 1103514964915290292)) (node (node (lf 963870385950048390) (lf 131951999451166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592303) (lf 16845537300) (lf 4362592303) (lf 4362592303)) (node (lf 1040479) (lf 11140464678) (lf 1040479) (lf 1040479)) (lf 70927023611969))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 127555698213028) (lf 2064508) (lf 127555698213028) (lf 127555698213028)) (node (lf 1044953874296242312) (lf 1107993270875504708) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13282160193960349040712) (lf 134155988795496) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678124) (lf 8855355988668131672116) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134704470204565) (lf 91268592222216) (lf 134704470204565) (lf 134704470204565)) (lf 140203773485231)) (node (node (lf 79724123619464) (lf 7379400270195359711248) (lf 79724123619464) (lf 79724123619464)) (node (lf 1405158271937331252) (lf 738675560435449868) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 680011) (lf 140747018862606) (lf 680011) (lf 680011)) (lf 1144050111280234678)) (node (node (lf 121508719730829) (lf 100067235512366) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241712) (lf 11006148635) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123709958095064) (lf 12348489776) (lf 123709958095064) (lf 123709958095064)) (lf 141303419248833))) (node (node (node (lf 13221798021) (lf 3522875) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416811) (lf 94568603549726) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886822541) (lf 1153059506604736582) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 9445831971600308535400) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538930286613) (lf 131954281152576) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426780905495) (lf 140746616209416) (lf 65426780905495) (lf 65426780905495)) (lf 13577380161132323242088)) (node (node (lf 10182981046450943836164) (lf 105562780467216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548467) (lf 1130534357749841932) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 7305658333195195957270) (lf 2056395) (lf 2056395)) (lf 114852675792889672658288700)) (node (node (lf 6509813789) (lf 131953475846196) (lf 6509813789) (lf 6509813789)) (node (lf 125908377215173) (lf 16845684774) (lf 125908377215173) (lf 125908377215173)) (node (lf 133056612319460) (lf 1153049056546455600) (lf 133056612319460) (lf 133056612319460)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3375433) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674276) (lf 8855247897879028072492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728595) (lf 1044953871208480856) (lf 1728595) (lf 1728595)) (lf 132507057873069)) (node (node (lf 3154255887) (lf 3187075) (lf 3154255887) (lf 3154255887)) (node (lf 134702322458773) (lf 139652339056726) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 101164465455116) (lf 118211661586583) (lf 118211661586583)) (lf 16309182643)) (node (node (lf 30238650327059) (lf 117658213859356) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074909) (lf 891797947900542990) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 11006246948) (lf 16980386013) (lf 16980386013)) (lf 115457138711704186097745982)) (node (node (lf 11611185285) (lf 117660629778496) (lf 11611185285) (lf 11611185285)) (node (lf 126458200129735) (lf 2056240) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443613413) (lf 9445840952411284226104) (lf 16443613413) (lf 16443613413)) (lf 3277079)))) (node (node (node (node (lf 1161938600137375748) (lf 3309863) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1035927981531652230) (lf 139652204838996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 1130512371275055172) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 9445777909713082318918) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490069641) (lf 3211609) (lf 13490069641) (lf 13490069641)) (node (lf 1071952929991475342) (lf 7822284274044454305838) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400518164) (lf 1153055655428358260) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8523751535)) (node (node (lf 9346855575561) (lf 95667175669776) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 1071941932593037320) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493385) (lf 1152999578522746894) (lf 123709622493385) (lf 123709622493385)) (lf 69826975031351)) (node (node (lf 237595) (lf 95669054717996) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 1153002877058244628) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 108862791794726) (lf 17114603743) (lf 17114603743)) (lf 70926084087873))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 13288824902) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 134156257230956) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 9298239976024551850036) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 7305793433487435923464) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1144046262788374702)) (node (node (lf 9731932296) (lf 6641602564839673528336) (lf 9731932296) (lf 9731932296)) (node (lf 171528109367348) (lf 85221546786828) (lf 171528109367348) (lf 171528109367348)) (node (lf 1827037) (lf 90169885884436) (lf 1827037) (lf 1827037)) (lf 1024123)) (node (node (lf 990895282651873420) (lf 116559910174766) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441906360) (lf 1044925283906158628) (lf 140750441906360) (lf 140750441906360)) (node (lf 140752589652184) (lf 13288128560) (lf 140752589652184) (lf 140752589652184)) (lf 9482770506746634698944))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350157) (lf 123155906297886) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970472097464460) (lf 16846225512) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9224444023324234301610)) (node (node (lf 112710479093893) (lf 3408241) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 9372026963314640552008) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511405016791359471638) (lf 666609713886167052) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 141303419363561)) (node (node (lf 117110136283283) (lf 131951059927056) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 1153006726154289164) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 9445561710542689075222) (lf 6510321749) (lf 6510321749)) (lf 141304224653533)) (node (node (lf 4362313745) (lf 105565330604086) (lf 4362313745) (lf 4362313745)) (node (lf 1026937276964864197) (lf 1130531060959739942) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047258181) (lf 1108019656671526960) (lf 7047258181) (lf 7047258181)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3457357) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1130538760896692312) (lf 14295916691) (lf 14295916691)) (lf 132507057823949)) (node (node (lf 3154370575) (lf 3416479) (lf 3154370575) (lf 3154370575)) (node (lf 9002839869819446395028) (lf 139654889193596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 8707754992490189996044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727329169461)) (node (node (lf 10256777044239291965458) (lf 138548935098396) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8389107741) (lf 1071941932995690510) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 108862657576996) (lf 14832803997) (lf 14832803997)) (lf 140204310388959)) (node (node (lf 99517413499013) (lf 138551351017536) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200121478) (lf 138004682096688) (lf 126458200121478) (lf 126458200121478)) (node (lf 16443547813) (lf 118760409858116) (lf 16443547813) (lf 16443547813)) (lf 3490077)))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 12416508041) (lf 138552827412566) (lf 12416508041) (lf 12416508041)) (node (lf 128107668906181) (lf 1130522266879852612) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 127557845188696) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3359067) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622097) (lf 8855337970971087274030) (lf 35737416622097) (lf 35737416622097)) (node (lf 117112149942421) (lf 8707493781512778776584) (lf 117112149942421) (lf 117112149942421)) (lf 69826438291503)) (node (node (lf 26939175854089) (lf 109960827043856) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418983) (lf 1130538755527983112) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687688) (lf 7969885230639977381902) (lf 123159866687688) (lf 123159866687688)) (lf 113039213249465437307715638)) (node (node (lf 1269907) (lf 109962706092076) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 10403102742) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 129753513033766) (lf 17114587295) (lf 17114587295)) (lf 141304359002337))) (node (node (node (lf 10000343173) (lf 3178809) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 109961632350236) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153092) (lf 1044943975603830854) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175145189) (lf 135255903092846) (lf 16175145189) (lf 16175145189))) (node (node (lf 95117487743115) (lf 3178857) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 109963377180726) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587207) (lf 108860778528776) (lf 48934106587207) (lf 48934106587207)) (lf 62129856946281)) (node (node (lf 12013707411) (lf 94567664025616) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 891797947766325260) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 9445624759837960749076) (lf 1810587) (lf 1810587)) (lf 2072827)) (node (node (lf 86441664369572064459407374) (lf 138550143057966) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 1130534359360454692) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 14496235568) (lf 942183) (lf 942183)) (lf 3187075))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 6641611587432091074604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862215) (lf 16846274670) (lf 7449862215) (lf 7449862215)) (lf 68727060930605)) (node (node (lf 7526974222789667537028) (lf 3277173) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973740181) (lf 9298113888429124780108) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 7305649320498383061004) (lf 119311441748119) (lf 119311441748119)) (lf 140753663541480)) (node (node (lf 117110136283269) (lf 94568469331996) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056363) (lf 738675560569667598) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 127553416003606) (lf 6241820749) (lf 6241820749)) (lf 9445872513900345131196)) (node (node (lf 1297071879068286992) (lf 123157516910646) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 1026937276964839556) (lf 1130537658029604902) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315693605) (lf 118759604551736) (lf 7315693605) (lf 7315693605)) (lf 3326217))) (node (node (node (lf 1188959098322862084) (lf 3408207) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 61026184060967) (lf 112161729380396) (lf 61026184060967) (lf 61026184060967)) (node (lf 1089988771796639890) (lf 1130537662458789992) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 3539325) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424767508531) (lf 698136016694919176) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061472918) (lf 129751768203276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104664576181)) (node (node (lf 118208171532435) (lf 98966650126366) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 738675560972320788) (lf 16980123837) (lf 16980123837)) (node (lf 9298167940976408625308) (lf 127554355527716) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1153061709118554334)) (node (node (lf 1324087980348203014) (lf 138551887888456) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 40136939708425) (lf 891813891691561016) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 134153572876356) (lf 7449944167) (lf 7449944167)) (lf 3178785)))) (node (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 15637880997) (lf 138553498501216) (lf 15637880997) (lf 15637880997)) (node (lf 1044953874296258756) (lf 1071964473856475204) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870068535266164902) (lf 135254426697816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446957) (lf 117659421818926) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704738771141) (lf 7305586267904576503816) (lf 134704738771141) (lf 134704738771141)) (lf 132507192090799)) (node (node (lf 3288473613) (lf 1179664) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675685179542) (lf 698139315498287116) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 761883) (lf 129751902421006) (lf 761883) (lf 761883)) (lf 140204310323383)) (node (node (lf 85837127663780156267462668) (lf 131952938975276) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543153) (lf 1107970730551590934) (lf 4362543153) (lf 4362543153)) (node (lf 12987084341976450695256) (lf 140748629475366) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 141304358772929))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 138548935098396) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 1098987171132375110) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 140753998184566) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835723) (lf 3309929) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 8855355995265201438784) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 129751499767816) (lf 65426781003847) (lf 65426781003847)) (lf 70926084186217)) (node (node (lf 7748434236364146507923) (lf 98965710602256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499755) (lf 1044920335097200652) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 140747421515796) (lf 1826971) (lf 1826971)) (lf 2072701)) (node (node (lf 122056462254222) (lf 109963242962996) (lf 122056462254222) (lf 122056462254222)) (node (lf 11953940565911115702276) (lf 1130511269750145062) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1990885) (lf 16375513136) (lf 1990885) (lf 1990885)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3227975) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 8855220876281263800364) (lf 130304812884133) (lf 130304812884133)) (node (lf 1504262753647902734) (lf 16510050422) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 110016382146554406048989228)) (node (node (lf 7527046286980976582788) (lf 3277175) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103916265447573) (lf 138552693194836) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 891789696731316236) (lf 135804250415303) (lf 135804250415303)) (lf 16577896691)) (node (node (lf 954862087049461892) (lf 105563585773596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 828747553117241358) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 9076770944255903072278) (lf 6241755165) (lf 6241755165)) (lf 2089087)) (node (node (lf 1315106070263595045) (lf 139650191573046) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 4899528711) (lf 138001057775664) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 134152767569976) (lf 15906709733) (lf 15906709733)) (lf 3244303))) (node (node (node (lf 1188989885118226438) (lf 3391829) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 96218744414351) (lf 138550008840236) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 1130537662727225452) (lf 46734814781461) (lf 46734814781461)) (lf 9298240007368016167084)) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508503) (lf 85221278351368) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603593) (lf 140746884644876) (lf 48934106603593) (lf 48934106603593)) (lf 139104664330421)) (node (node (lf 118209782210711) (lf 112160789856286) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 1130511268542185492) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 135250937036836) (lf 8523620447) (lf 8523620447)) (lf 70927023841377)) (node (node (lf 10847144912193109417990) (lf 131955086458956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745221) (lf 1130522266074546232) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 118760544075846) (lf 7986864231) (lf 7986864231)) (lf 3227941))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 90119) (lf 90119)) (node (lf 15503646887) (lf 131955623329876) (lf 15503646887) (lf 15503646887)) (node (lf 12101532535098123517960) (lf 1153022670079524920) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 6912794663) (lf 135253218738246) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907717) (lf 3473751) (lf 9731907717) (lf 9731907717)) (node (lf 130853629149350) (lf 100067235512366) (lf 130853629149350) (lf 130853629149350)) (node (lf 64327135043605) (lf 1153052356893474926) (lf 64327135043605) (lf 64327135043605)) (lf 1957999)) (node (node (lf 783713206245908614) (lf 85771570872336) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104730988573316399126) (lf 10402988040) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054346960968) (lf 9445480641351349747726) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 1135041811574325428)) (node (node (lf 963870386419851398) (lf 1294366) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523358271) (lf 1044920335634071572) (lf 8523358271) (lf 8523358271)) (node (lf 778271) (lf 1153012772662280230) (lf 778271) (lf 778271)) (lf 70926889525345))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 127554490237064) (lf 2080894) (lf 127554490237064) (lf 127554490237064)) (node (lf 1663051) (lf 1130538759554515012) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 135255500439656) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42333143965709) (lf 3473761) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124826914795126800) (lf 9298077846437966217268) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406084) (lf 9127198728) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144046262788374758)) (node (node (lf 79724123619464) (lf 85771570872336) (lf 79724123619464) (lf 79724123619464)) (node (lf 1405158271937331252) (lf 1130493675819008012) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1007691) (lf 9076770939857856561166) (lf 1007691) (lf 1007691)) (lf 1112522164304265398)) (node (node (lf 846763051944411276) (lf 105564793733166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197728441) (lf 11007123492) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942040) (lf 972878680487821360) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1157564759124345056))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 95668115193886) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464516) (lf 14496784472) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 15906726059)) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638464533) (lf 138551351017536) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 8560262102494514708488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13577380161132323242032)) (node (node (lf 10182981059645083369476) (lf 109960827043856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 1098963530625744908) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 91269531746326) (lf 1663131) (lf 1663131)) (lf 114852675792889672121417788)) (node (node (lf 4362330129) (lf 1474612) (lf 4362330129) (lf 4362330129)) (node (lf 117111478853765) (lf 972868789379727398) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1071986461069115440) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3408201) (lf 11208351879) (lf 11208351879)) (node (lf 1062944631225090188) (lf 9297969755648862617644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 1130531064315183192) (lf 5839167571) (lf 5839167571)) (lf 139104127639757)) (node (node (lf 25840603750411) (lf 3219847) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 131956428636256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 8707691942095406694412) (lf 135804653068487) (lf 135804653068487)) (lf 9224480056519836713138)) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 10403037198) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 101166076067876) (lf 15101304989) (lf 15101304989)) (lf 115457101795695841518534718)) (node (node (lf 15369347237) (lf 123158187999296) (lf 15369347237) (lf 15369347237)) (node (lf 117661167575174) (lf 138003205521456) (lf 117661167575174) (lf 117661167575174)) (node (lf 15906676933) (lf 108864805060676) (lf 15906676933) (lf 15906676933)) (lf 3326231)))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 12416508069) (lf 123159664394326) (lf 12416508069) (lf 12416508069)) (node (lf 128107668906183) (lf 13154607172) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 9445795924111591833670) (lf 15638257831) (lf 15638257831))) (node (node (lf 900799099506311300) (lf 3277145) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416622125) (lf 8855301942174068244526) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530437) (lf 1153059509691744372) (lf 119311307530437) (lf 119311307530437)) (lf 69826572574767)) (node (node (lf 1140973581) (lf 98965710602256) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669479) (lf 1130534357481406472) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905638600) (lf 101164599672846) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 13798732086116386390102)) (node (node (lf 253979) (lf 98967589650476) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 747682760361295894) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 9445624769733565399078) (lf 15101321375) (lf 15101321375)) (lf 14167680482238421401664))) (node (node (node (lf 4630683653) (lf 3473717) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 7527046286976412385308) (lf 3154485291) (lf 3154485291)) (node (lf 128656552321162) (lf 16845946950) (lf 128656552321162) (lf 128656552321162)) (node (lf 16175145191) (lf 135255768875116) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017453136398098442) (lf 3195235) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12282405043) (lf 7896071254737473241142) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 107761266884616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1144046262788341934)) (node (node (lf 1204243) (lf 7084324422609508073488) (lf 1204243) (lf 1204243)) (node (lf 106115288719541) (lf 828747552983023628) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 9932505108) (lf 1810643) (lf 1810643)) (lf 1040507)) (node (node (lf 8117414155484147122316) (lf 117659421818926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17181450428) (lf 1062939682415673380) (lf 17181450428) (lf 17181450428)) (node (lf 843877) (lf 1044943972181000240) (lf 843877) (lf 843877)) (lf 1157564758318907584))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 131951999451166) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854107422429315212) (lf 15838961772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941613)) (node (node (lf 112711552835717) (lf 3457393) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 138551887888456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 81373255860236) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141303419347177)) (node (node (lf 99516339626117) (lf 138548129792016) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 1152998479011733516) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 107762206408726) (lf 6510321741) (lf 6510321741)) (lf 141304224653501)) (node (node (lf 6509797393) (lf 109963377180726) (lf 6509797393) (lf 6509797393)) (node (lf 954875284611965060) (lf 1130533259983028262) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047258149) (lf 107764488110136) (lf 7047258149) (lf 7047258149)) (lf 3227913))) (node (node (node (lf 13356032135) (lf 3490125) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349415) (lf 7896107278036934131756) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309215443) (lf 1130533264412213352) (lf 16309215443) (lf 16309215443)) (lf 132507057823917)) (node (node (lf 81604190059559036492267526) (lf 3441021) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857884217955877012) (lf 85221681618958) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 9445624755439914237964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13724936101522781798484)) (node (node (lf 10256777044238822162438) (lf 139648446742556) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559221) (lf 1130534357884059662) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 8707755005684329529380) (lf 16980353229) (lf 16980353229)) (lf 9445881521099734106334)) (node (node (lf 125906229502117) (lf 139650862661696) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 138005084799024) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 127556503011396) (lf 15369543845) (lf 15369543845)) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 15637880999) (lf 139652339056726) (lf 15637880999) (lf 15637880999)) (node (lf 119310502109321) (lf 1044942876092203076) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 129756868477016) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3391835) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446959) (lf 9371846805035894243374) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510599237829) (lf 8707502788712033533960) (lf 121510599237829) (lf 121510599237829)) (lf 8523735087)) (node (node (lf 3288473615) (lf 112159850332176) (lf 3288473615) (lf 3288473615)) (node (lf 135801968320663) (lf 1153006725885853704) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671304) (lf 9445624756539425865742) (lf 123159866671304) (lf 123159866671304)) (lf 140204310421719)) (node (node (lf 1269899) (lf 112161729380396) (lf 1269899) (lf 1269899)) (node (lf 8657575999) (lf 16845553686) (lf 8657575999) (lf 8657575999)) (node (lf 1144037465621446814) (lf 130853024677926) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304359002305))) (node (node (node (lf 11074084997) (lf 3211577) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 112160655638556) (lf 11611234443) (lf 11611234443)) (node (lf 12249052438445024641036) (lf 1130531063107223622) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15638241481) (lf 140753461313646) (lf 15638241481) (lf 15638241481))) (node (node (lf 112709673787531) (lf 3211625) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 131953610063926) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 7969885227341442498568) (lf 65426915254343) (lf 65426915254343)) (lf 62129856946225)) (node (node (lf 14161191059) (lf 7084333429808762830864) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897460) (lf 10403020812) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827027) (lf 127553281785876) (lf 1827027) (lf 1827027)) (lf 2089211)) (node (node (lf 122606218043535) (lf 139649654702126) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953868503918762827780) (lf 137999849750566) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1594336947366314084) (lf 15570108464) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3195139))) (node (node (node (lf 2617434119) (lf 3342661) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238057828838834188) (lf 7084333445201925619756) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449665551) (lf 16375832692) (lf 7449665551) (lf 7449665551)) (lf 62129722466349)) (node (node (lf 7527046280383705464964) (lf 3342709) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025331) (lf 117661435084876) (lf 134702591025331) (lf 134702591025331)) (node (lf 122610110881991) (lf 90169349013516) (lf 122610110881991) (lf 122610110881991)) (lf 140753663525096)) (node (node (lf 810733704834072708) (lf 95667980976156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056347) (lf 747682759824424974) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 129752439291926) (lf 8389369941) (lf 8389369941)) (lf 9445872513900345000124)) (node (node (lf 1297089471254331408) (lf 131953610063926) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 1630279) (lf 1107976778201088038) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 127555697705016) (lf 7852564549) (lf 7852564549)) (lf 3195149))) (node (node (node (lf 9740205138888510980100) (lf 3440975) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060943) (lf 116559775957036) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 1108013062084804712) (lf 1744981) (lf 1744981)) (lf 139104127590605)) (node (node (lf 96216999387271) (lf 3359103) (lf 96216999387271) (lf 96216999387271)) (node (lf 65425170178103) (lf 698139315229851656) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798001593970114710) (lf 130851279847436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 134706483601589)) (node (node (lf 118209782145171) (lf 100066161770526) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 747682760227078164) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 129753378816036) (lf 1826911) (lf 1826911)) (lf 1148555360443678942)) (node (node (lf 1324114369164197927) (lf 139651399532616) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57730333745223) (lf 1130512370469748792) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 135253084520516) (lf 7986815079) (lf 7986815079)) (lf 3244321)))) (node (node (node (node (lf 872488965) (lf 3506479) (lf 872488965) (lf 872488965)) (node (lf 15637717129) (lf 1966192) (lf 15637717129) (lf 15637717129)) (node (lf 972888033719779464) (lf 1130534361507938372) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1908841) (lf 140751984918616) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3539291) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 9371909855430677545006) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 82472499068936) (lf 119311307415701) (lf 119311307415701)) (lf 140203907735783)) (node (node (lf 3288473609) (lf 138548129792016) (lf 3288473609) (lf 3288473609)) (node (lf 1107986125593821334) (lf 1130484879725854732) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778323) (lf 130851414065166) (lf 778323) (lf 778323)) (lf 140204310192311)) (node (node (lf 103914386137229) (lf 1409068) (lf 103914386137229) (lf 103914386137229)) (node (lf 70922862534705) (lf 882795697320525860) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345490649) (lf 9445777892120896274470) (lf 141302345490649) (lf 141302345490649)) (lf 141304224686305))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981860438154) (lf 139648446742556) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130305886871693) (lf 1130537660177088582) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 9076897081329353392216) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720901) (lf 3342697) (lf 86321394720901) (lf 86321394720901)) (node (lf 29140480991253) (lf 116561118134336) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 130851011411976) (lf 65426781003799) (lf 65426781003799)) (lf 62129722695729)) (node (node (lf 1220629) (lf 7379562399781945344016) (lf 1220629) (lf 1220629)) (node (lf 516123) (lf 1062934733606715404) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 9445705824631253565460) (lf 1728715) (lf 1728715)) (lf 70926889558125)) (node (node (lf 999886538786652302) (lf 112162266251316) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747322053) (lf 891803996086911014) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 16509747248) (lf 1925351) (lf 1925351)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 3260743) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 95669054717996) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504262754990112782) (lf 16846340214) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 110016824881924623227781164)) (node (node (lf 1171471) (lf 3309943) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 9395634188) (lf 119311441649815) (lf 119311441649815)) (lf 16443662515)) (node (node (lf 7822230220957683957892) (lf 109961632350236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 1130504671069667342) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 91270471270436) (lf 8389369885) (lf 8389369885)) (lf 70927023792239)) (node (node (lf 1315106069726666756) (lf 109964048269376) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 5839052807) (lf 138001863180336) (lf 5839052807) (lf 5839052807)) (node (lf 16443580645) (lf 135252279214136) (lf 16443580645) (lf 16443580645)) (lf 3195157))) (node (node (node (lf 1188989885118226436) (lf 3424597) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 131403384971431) (lf 139649520484396) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 1099009161364930670) (lf 64327403610181) (lf 64327403610181)) (lf 8855504637150434525356)) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 30239992635415) (lf 137997836484616) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 81373390077966) (lf 53332287348809) (lf 53332287348809)) (lf 1135041812513980628)) (node (node (lf 819742003734659206) (lf 116558836432926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091053) (lf 891797948303196180) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 140748495257636) (lf 6510338079) (lf 6510338079)) (lf 70927023841345)) (node (node (lf 12282355879) (lf 1671244) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 1130531062167699512) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 127556637229126) (lf 7449927751) (lf 7449927751)) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p31623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98c3778237046a040a3a6c74f0e9a1cd420b80850116086c0f1825907523a740ca846d06b204d42554e9d8036065c74e8157095614dc2d28f1b9e36074c0e78a329e3b3c7450d4fa99f523e7e08b810f19bd3e5e3a7874d0e6a1b2c7cf81e304b217142358f9709563a7477081569f3f3e2c131834d1f3617142368f9f0dcd1b9636585e7088a097c130825b07aa19ec39e87350e961d347d584770dca0d643778fa11f5b026406a4fab832e064406a4fa99a0a348c68c8d131a0212dc18189d290b711ac37346e586b2171415c82b30dca3e840ab84aa8ddf17cc30886ef022e340c68d8d231f523482377cd091b7e36d46b28dbd1b5a015436d84b70bb20f843778fa710b53ea62ec86db0c4e1bbc45b8fa791ce234a7d2c09902013e8e16a81569f4302e40d5813500353e7e3b486e31e6e1aa27cec7690d4d3e6e11b801a9f33242448381c512313e5e2a1834f1d1a1da43734f959eca01f27c9c2fb03f53e4602d83e091ab231c46a4f8f855e0d627c6c79d020d3e2e1a4835304c53e2630a85c49f0f0c0c03a81fb1f0b1ab43e54f838276135423a4f8180ba04a27bfc76b020d3df62a48f270276017c00d82370436098a7bdc48f1eb53de60ef8f7780f23dd63fd8f7391ce1f327b8c8b91edf236c4134f6d8c4a3dae0fc8f698d5a22d27b3c8e510453d9642c88e50f953d8e00b801902013d8611a82849ebf1ea435483711ddd3d76477887f91c621fa72dc72d1cb53d6e20b8f5980720f4a74bc7691d2d3d5e2e287390dc215227aac4150c753d4e47c883c9ea30e141d24f4f86c21d0a3a0c5510e813d3647288589e9707144b94f498a6a151c22447438e5a1d0a7a3c11d19e53d1602f808e9e87046408f8cde9e8324240e189129e7f0a1435547418e5a1d0279ec2010d553cee304863a9e731aac79bc23506b13cd62e683fd0c4d3cce194880511ca20d2798c6fd0ead3cbe09981589e5b16543ba40d981b2004406e4f2b8ad20efc2244f2986d619643a34f27832606ea3acc7370b1a1e743b9861106ea15943ac8f258c860582790c58d1e413c8e2ad86531cb53c8639b879d0ee93c7e29a852d03793c760e781c912a5287650c8a1d0f12279a78dc967039a279a78cc56f0eb1058639a87570eb21b742f285c482b7056c00981609e2f010c1e747b9801a1ee43db4f158c9210ba761c06d1d853c4e72b88a29e23064401a815302960cdc1d38085003615b40d68f0f830a02640dc4ea780023a9a761c4eb1d853c362f083cc9dbb01fc2818edd0fa13c2e35c85f50c511eee2e781de8f6b20d441c87b50f76236445d8f098e2616c43134f078dba0c443934edf80023b7a782c2b706b13c0e2b4844c9e03010c0ae4eff9dce20da77ec01903013bee09981849df326cc3488a1e8eef1cdc3bb4ef7808a006a77ac4770a053bce2058ee29de3179c22083d49ddf08d41314b6d96de2db42a44eed9dce22da775c5ef008a0f42774c8a110a93b9e47387fa9dcb1b743934ee38c1a0fa2770c13506b1200e099804105ca05723dec7bd1005028e0cb80a29dbf17343138ea107753a9e2818ea707753b76463888e95530b2c5544edb8c26186c1434e659cca21e276cc6430d4d3b5e43988e89dab1cdc10686150c321dda769c61b07d13b4609c817e9d9f1b8c2e24ecd826605fa725c5671c953b2e0a88ec98296006a763c5c30e013b1611a82889d87185c1f64ec18c360fb2757c1911d5d3afe30d820c9d7b0dcc1d747d991b61f6275dc375075d3ab60c88eac9027204c439c8f910e51f8646387e09187236c4614eb98ac6112275bc56506f63ad639a87589d67239c429488191f222023e1c7c310f120564768814911322ac44447c18f822212758c83311c621da752c1911d493abe2b88ead86e606b2755c85511422002754c3711d013a9e42988e7111939362b88e4c9d4b15cc74e47718e6e1dc2751c0010b9a0ee43138ea190a6239c45b4e9f8326065c0804e9d870206b274dc6430cf9232e46586c69d3320b447188ee9d2f18443534e95846a0a1a749c60b0c753a462ef87010b8218ea747c5b90e453a362e085c30d4d3a2e2dc85bb0d4d23de3088722919723dc47c88ca919f1f0c46747c986d21f22744ce5711d13a1e39785850d1a1d82742c37107510a3618f834d05193a0e06681ac9d0308d41344e7f900a23944284e7d885a152273dc73506fe19e43ad4e698e5a39a23f4c8ed0fd139e628d83a49cef078c1bb82629ceb03f40de4e73827606ea415c8ed105539c623384ca9cdf01b41f44e6d8caa09523e4c55f0caa1d1a3dfc23506ee0d6228dce5910951466396836b0caa1b1c46588cd0f921efc43988eb0e8e146428d492981da24a2735c1ad03520de40ae4e698abe1d12733c5df0c7521362f583d28d5f1fe4356c8e51009041e35685bf0d5d04160828015020d1f1e48183a50f8e2132410c7c7104122b63da88ad0b6d398e73187649ccb234447f4e6391fe2076468881c9cc309ec465881991f2206272fc133003539760c981bc9cb71b1c3a388cd1cb323b447547f191f21fc23f9c90111561fca72bc8f911ed39561d483450635394e47b88ff0f921f0c47488790e8e146e28d845e9ca30cd4727c36f075139360c880d11c970df40d647c58f8a1fb267bccf519be1adc67b41ab832206aa724c42b088d391e32683530a91) (ReplayFast.packedGroup 6 0x3a3415d4dcd8e4a3324142828b01363a2c74680d70e020efc50f8a27142628944cf8a09138e2764386829f0dda3732788c5ad0f4a1e8c7884f8d87523f12788c10519923f047c68f11143d3f1674e85671efe261c0e389ea9f8704cc0c04fc18bce11143424fb98ace3e5a7d9c4b91f5d3ec643588ed10e93eb60e489729f5303943488d1e9cc709ec3978e629f43211c45f4f478bce3a6a251c02904a2077a0d6c08b094606b47af47fb823a3d1c66b8cf119d633d42fc86bf0496189445b88b511ce23943fd885903be077400082bd07c2057425c813319a106b67db8193034e06b4296856d18b6064c72881bb1f3f04cc0ae4cc99f3e332408e8d089f17342468e86bf1a353c467d08237022e1adc68e45978132040a251c1a1082e103420c80850116023425185e7088a0f5406b80dd0ada026c0d5815318b60ebc1d483330b2e3c447af4f538132035a251c4a3075e316a251c4a31e363d7c0c88ec91ea6035c00d843d088639cc0d58595026a04cc3d7835903721b4414081029ea73b240c880bb01323ee40de852d0b2a1d6c3d54ec98e6e1cd43d544a39ca20ea419984a30b2e3b247af81911e1e035c1df84430356057409981351f153c3e00c8f0e9d93034c78e8019032e3c3a2cbc59701a63c740cb80990b2606f22cbc1910b2e3b247a9815d035614bc29984ed06b21b8c15d4f53877e11a406b84ef013206f40bf4ec9832214dc296853b0b2606ac1ac8ecd05761b8c27945978322006423880d7088606ac099813509de14ec1ac44a386a60d5404d801b01ae034c21e8443035604cc09b85490946165c2c98f5e8b2f0d4c2cb81b902060a043688a1e8b2f3efc3cd85968947026c2518f5e8e9b1b7438247258e4a170439444a3835604cc1a981b902060a0411b829f133d08de6dc8dbb0d6a36da0d0c419010a022c04681a11d920dc43a68fa9075e0ea410d8333046e1acc7db84a301723eb413283551f3608d47d88fb2846f0dc41d782371f5a128c7db4a1986863d4c47442378da209941aa82371f3608d47d88fb31432073c4b44e73832639cc2a44fb39c9a3ee47d94fb1832614b47d84fb3832606ac3ad81330f4e16540dd476b82961daa7d6c5e7088a096c1ea8fb3032603547d68019037206f42c981849f6715b47d94fbf943207244c244a39c9a06440d381ad09463bc41ea85ef04d53ea63a68f5e9df31864106474d9d92068420b8085011602343a68e4d0ac63dfc7cb474d8b5a1e941b8874d0b4a3dfc29e8f971c963e947d08ec51df13e866dd81171a3d3e5e4b581c1130d1d362b385610e993b2620b808b011a316c764834706920df47cb8f7d0a5a15842b18fbb037a3bc42f78fad04cd3b2620b8c5b0b5a1de40d08419010a022c0468fbf0a5a14ec29e858d0b1e3e5c0d68fa51c9a3ee47648fa10bce0d643ad82350da23f040e38fa912e60a644c24fc192f227a44d389ef0d1e038468f4fa9838e26244b9898b130a25f439683611f513efe2d285670ac2158c3a6cfbb1de217bc3a64fa98d1e3c8a372c1d313d5068620b8085011606842dd8fa91d923c6c0c88e4d06fa0f542b686e503593b267dd85a51f2e14f4726837d1c9602e40d58ec907a93ea60d086430c960dc47d44fbb8ac2158c1ea41a18342105c2d6890318b53ece0c8837d035a02e40d5801b1f4204cc7c5c3590a7606ea62dc9eb03a6286a481c371075d1b960d580b91d9116b62d6852d0b5506863438417081a0214045808d0dca06841b88fb3045a3e6c11a8e510752086c1998f8b1c9a3ee47dd8fbd12061e743d2810692071de44e38a1b13b226cc7af82ad07123f0450985791f7e287c3d0879b144a289c39683670e1a1d9462d884592060d0c42788449f8311c42c984ec91fb0c14419c8fd11c620ca7dfc2991b7e36d425b8dac9f7b18443b487229f7716f423983d50ada052c2554fb98bd60f542b684a503553e2e1b8826b1f361d341df84431f1616947db4f8b9f163dfc7dbca1b1f6b073c4b54f8b82b60d341a98f8a9f6706841b886e51f53099410d83a89f1714dc09e81870b163d7a3b5c56d035506863728417010a022c0d08f97032239341be81ab035a02e43b582650bde3bdc0a583d48ed73e5c1be8191035a02e40d58e4d06aa3e6c11a814b026e0f542dc8e970ed61ac274bc42f0a91068637281a11d391d36132826b046e03520d0c08b0e9a3a5c1ea85ef0bd616e429a852f083202142b3837d04ca09ac1a68f9b046a0684177813d1f520d347c5813c9f63040c0de4faf93ca074c5074f8b9f160cda7d4c225041a3e2e0b98f5f930e072450d4e9d92d607344f54e979c9a158c78d474d8ada158478d46ef832206b2372c6cb0bce105c372874b0cf60efc72684411f2e0dc41d483350e0d1b961f7808d0116021420c840d082e1b9436585e70dde0f547788e7b1c9a10ec7cb83711d3a0ea410a821b1f16098c7af8e97069a0d5411b8f9b046a1dac3a64e9d882e022c3778ef10bce0f547268f9708760fbc04680850832103437286cb06e23a741d44f979efa3c6c7bfc58f0b493df67be81c7039a254a7bec95d038225e274ec21b1f16184430a8417081a0214045808d04c60d341aa82371f3608d47bf874d9efa152407f813b08e20c7c7d446ef87de023404580850832103420b86e50d96179c23b83bf0cf61cf43a78f970e9a)) (q (ReplayFast.packedGroup 6 0x35e43ae86410d9a117c6bf88790e7e2344378878f10820d741a1502985f240a281ac60b0c0e013c27090350622061477287290e4e04cc6bd875d0db234b401080790f9a1f5481288e7108e1acc6b288af120a16dc31f8d790d9a35fc39f83a30f1d40a60fd9029100940d60f9903380e6088a818c27303f140b63938fbd096635e42ff83e0928f181c0fd83e105e612cc39347919ae635b40278d77128e357c3038791205a350c25c8f959f2a0f82816cd6d128e357c8158311205a27ca817c6cd1af140b6305804f0c72402c812c6070f9a1f543e988e7108e22844578863101a0f840fc84b304da4092815cd6d1ae6013c6be8f95204140a647287cb00f9409e3b486071f7a1c942e184b30d520f841368861202e07e23c8cd6d1aee251c6af86071ae6013c6b3807d0faa1f4c42388a110c62414406902107c207ec0fc8d7d09660bcc1368d6504ea35e480787690eba35fc360839f0b361e42812c7270b861b6435585b70c7e35e24a3c2170c1e35cc6b6804f00e6359c03e87d50fa6211c4508863112620a48108d7d2046350c18b820d04da35941ce8947055204ac35b82831af1408e6b68d73204235f46b384b907c214142ff859b1af235fc3b486cd13e616ac08350218c0612dc1f049478c1e0c5c10685ab128d407e7f58d7b00c2357c02f8d43001e005c17c8f331f1a34b4402849f11ca057441a82bd065140762ca8f269fc73f8c4074f3385f20b2c7998f8c9fd3003c7f4501b893e056280cc2e302b9405e450880ca02b14e422350138b92189a808c60707f2340c5d381bd0226165403e87d50fa6211c4508863101a0f840fc8457096e09b46bc8d7d201f184439584db8b861ac226ac4db09aa15227e2c06b1abe01b46b6860700ca340c001800104e63f140fc81b1101e211c43183e1096612dc0c1900d862235f2805c3ef00fa402608f8d64a00f09d40fc50058bf616da801c74b200319f42e186fe9fff0aa415186b70d7609046bb8d7f0e9619f434085c308621bfc23b83b69ffb175c23f83ba9ff719f434085c308621c041db8ff988fe35ea3a7c2191aea359435c8f0b073a3dc415445ab840607fc20f84230bc218e413ecd65194209b41f78bab174e102c20a8d6d1ae6013c2d58d790bfe0e7408f807d0faa1f4c42388a110c620a41f082a9054612cc25b84570d6e1aec1208d7d1a0635dc6bf872704fa170c371867d0e9e0d624a4c2cb028d16ae650804f1aca0a0c681811500fa1f544238863194235946818115009e04ac2d583e10c0635f47fb8e8d0e2e25222d5cd73096612dc6be87250ed21db42d58d7f0b36252a7fbc7230d4a171227ac40d1eb113ce279853709e93fd60378ed29fe711a42784ff18dba17ac2e24fef89020eea7f6c05907e613147edcfd91fb605ba7f5c5eb093a3d6a7f4c49d10993f9e012807a9fcb0c0c7c64fe3908e22fc3114fe187de102431385cd1ad53f7e011801f19ad3f761f0816b1fb73c4442f49f1897227c27ecc603098a0f827ebc1a5009e3f5645e8fd380f63f4645087d29f9f185c03183ea9f9b00cc0908f529f9701440d9816a9f930144049800c9f8f1bfc15987029f8b09cc0fc80ef1012236c3ee4fb989be0faa7dbc013001e05fa7d9c00f03013ebe0fc8f8500f53e362fd805703f53c7e0b7880b1e23231c3f242f180d20fa2176c2f1068a0bb2787c5611b9b162c2d24cf789ba0f920c3c5330a5a1dca0c1c187002e060a678c13302ad1c1e2b0850d0b491c0e38385bd0e051a1600c80bb1cd51a0634285bb0d0133462b2879f0b51333e396855b01523ca432c825514c723c440bc8d1102d12560d481331cd506ee2d2858d0f5216b20d2c5f90c4d068e40280e503f10686117827a81bb03740d08417081a1064042808b011a0fbc6678cf71ebe068c2c981a5036e06ec24a41a59ebe164c78d834903720694531811d19a233c47d98cea94c736d46d68fb31a9106961a48345033e06920ddc08b0342333c04680850832105c06e8cf71e360de43fd8f5f07de10340d1859307020d240db83c119923c3c0cf81ba8ff717bc0f844958ff612521e0c317062208920ddc4170116023406b83bf078211140f88707037512566da8dad092a36fa3fdc1171a32344c6918495896e3eba0ddc495022e34646908d1d1a0606ec67f44959a5e36d46de8d6509060b344e041a58a6e06dc04c813d0035068e78d83791ebe0d2c1a48f27037a068c24a81a50132006c06b843d1ce5125678d81a90ada15c477883d50b8e17ac2f7849519be34bc6da8dbd1b72359424182cd04a2298a0d1c1330346028400d4495823a1fea0d1c37906960d240d1815d092a152267bc3731f6d1466346829f0a3123ae13d88eb11da206a667c0dd0342105c20c8085011602342d68dcd0f3a1e941b98f971efe3c7c2b08fbb199e3bc450f8e8b19ed373620b8fc499f31ac436841ad8692163c0de40dd8342105c2068419010a022c04681ad1f1a085406e8fc4999f026406b85631efe3e923fdc7fb19e2335c67a8ccf19f206ee1258483133103767c685ad0f3a1e9419983351b9a064c7bf858f1e3e06ec29785330ace15842b18fbb1de203742de85b90b761c8c2768185003204e41ac823f0502287c67bccf7023a08da6e6cdcd1f7216926e6c5ad0f4a1e743d1853b0a7a162c7888dcd0202006404f8359050e) (ReplayFast.packedGroup 6 0x9b46b283e920b6102c6b5802507723ff41dd84311af611dc1308d7f073e0a8c7ff82411af21d36321867e84c339dc801874b04c2096c7e3835880ff01f4000807e8de31f343e988e71142214c41d832906560af4829860d0bba18ec2058d6b1aca00947fe83bb073e35ec23b8d7f0e961c0a2ffc7911ae618342ff8d5f009a01f43e687d311ce2284429880d10761bc46b3904b1ee51bc6824804d0c1a177419481fb057a18043a68d791ad61b24349c40b0c7517fe82387911ae617fc000804b00fe350c3e684eb062e239c42990448bff1e446b9860d0bba01f43e687d50fa6239c42388a110a6224c41d88290bfe3afc822826d09663594281905b08ee18ec2058d6b004a3ff43a68d7b057a141482c832c8bff35cc03e87d3114220ec3e688e710a60bcc19482bd2081093601283ba812b026c6ba8095049a357a1ccc6c9209e35e213ec6430d5509366b68607009e17741268d670732007401280211fbe1ca46b58d2d1ae640ac22283d508ee09f47ca84b309723bec6a1427d809e0bcc18890251a86203c25c884704f90e66303804f00f21f343ea87d311ce211c45088af10c620341f0902503f209b41cc8d7d0e1616dc31e86931af216ae36486090d550e6630381f904da4132126cd6d0c0e013c8148d43049a00740108fdf0e5234b46b9813300fa1f543e988471142218c40683e1204a12cc179818900360264808424d8c0e013c03c87cd0faa1f4c4738847114222bc431880d204a07e417d826d20a1090e3648ed8812b35d48238d750c1e35b4027809b0bba01cc04a8d73046701f43ea87d3108e22844318829046608342d5826d1aca416c31d4233a04235f430783171a8612e41f085ff1af21b2432181ff0d5502566ba860f013635b402785dd0c9e2ea45d2872900f21f343ea87d311ce211c45088531022234c431882920ae0bcc106826d1aca416c7aa8d6b07760ee423b84310aaa1bc46be860305ea0bdc1f084290b0212f42958897113a225447688ab11f2233442188690872090c15182a7073e0e6436283430d1602541194243849a090c1a14e77a0061d2c11a8e770e051bc613682f317563fdc6bd86f10e4e1c8c81684d91afe1dd41cf86430546090433f46f18b861b6433f867b04821cf415183230de1416e35986cf055241661cf8d7ea0af35b4027872900f21f4c450883b207141561ce832a9fef1b7428287270e463fdc26c8774a0a71b3c6bf839f1ac941466be904d8c16251c2e186d90b6e1a4c6bc86c90d55141636e874b0dfd130e39383171a85026e6ba8d7709861e446b9809b1abe01342828d6700fa1f344738853209a3b8c2058d6b004a0eec1dc8ffd0902412c23b84331af634b46be8cd705c60c0c01d8f9f1a85413e13a8d64a09b01343e687d311ce2284429880d03f618146be8ee3081635ac825c02507763ff4240874d1af60b8c6964505a0961e446b9804d00fa1f3447388530fa62284406883b0a0a350c82682fb1afa13ac822504d809a07ec1948ab50c0a0af42058d7d0e9a35aa282c791009a01f43e688e710a61f4c45087cb11ca1f8c41d87d5108e224c17c8504a0971e446b9804d00fa1f3447388530fa62284406883b05e607ec1948605057a35f4820c9f30e9a4102824c2f305f241142758d428137026c823c2171acd026e04d8d7684fb224c281409b81363594306807307d2102c31b8d6b004a01fc3e687d311ce2284414885304f9411630683eb0e4e102c36e8d6b208635ea04dc7911ae6183417990451a860c4c04d8f739ad6102c1f4409b804a026c03f819f9ee6214a04dcbab174e00941dd83b9090201fc23b84331a5a1f4c66b8133114200ec41d801b0652026c15e8359033e057a822c2f30f22012c03e87cd0faa1f4c3e588e7108e22844728853112620ec3f1850586560ca415e8504a08700947fe4505809635cc8218d6b0e9a35f425d8505039605c2821c40b13e51d3601283bb1ffa11dc6bd85df0e9941062058d6aa07f181418181fa8f23183420783e8898735dc6ba8d6d09861e42320c0430c81409630381fa84fb0e743078d65041a09b415482a30d66195c31d827d077235aa261c4c31abe409481dc2171ace013c39480790fa6228441d903aa07b11dc24f83bb1ad540ee1799039a06e0caa812c4c31abe183c8128d7d042e359c106826d1aca013c39480790fa6228441487d5108e218c30183e110761f3447388af073a0cac15482a30e1619442db5025809e1ca403c87d3114220ec3ea8847119220a42618d5f10c640941878d6705e60cac1878d67206f0e746b2503582d200340d8809101d2042468150258c1e083410b826d1aca359c43c8d7f205a40942ff8d790ed21b34746502587c212cc392875d0ed235e431f86b70d3121e6360839f0551130e027872900f21f4c450880d0faa211c4318607098635f47ec81fb1a860bcc43c4729803a0094010872890f335f43038bab0f9a1f543e988e7108e22844578863101a0f840fd81f909661c2c13681830b6e18f431f8d790c121aac35886cd0b2a1dca261c607009e40d46a1807d0fa6130c45082f3101a07ea394cd2d1ad6127c2f08641882a0f4a261c60b0c0e2ea45d287cd0faa1f4c81288e7108e22843598d65115e234c4318905101a0f844a381fb03f212cc26186d90dba0bfc180827304de09d439485b71af6))) (q (q (ReplayFast.packedGroup 6 0x39e696813100ce340c3078d67008e1f343ea87cb11ce211c47288530f6e1f7c43187e31fb235f407384151ad6081425982af08ee0eec0a382cb0b8e174c6bd8d770dba115c37885c4840b1f2c47287e30f9a239c3db816b01d20032073cd2d0262019c681860f008e24fc00686dd040a080439389a90966039c0b54faf9f5e09cc6b250278b861aaa7edc4c505fa3f6a157cd2d055e35ec7ffc5d7090e0eea157c5df0dba1c1437f8727055e0dec1734edd80f63e141db45ff8bc2177c6b585ff1af52aa63038edd076f0be481240959aea02546508fff076d1f7601a808e876f1f7404a8ca11aea08846b68d67076e350c08582191abe359402d8607209a023c20d84190c6e18c431c8d731fba35f4554904f07c22184450880d204a07e417982751af2409c2d683b118b5413e0998d5f00b63594259818505e64094806c80511ca20d482a4aa99abe35cc6b5860700b634b4240900d1ae6359c6af8fdd1afa12cc6b28aa9143e1b742e282990e4226cc11e86a5050d4136019811d19ad0ede02c810b0432357c30382f9204a201c40788e7108e214c3ef886307c212cc25c8d730836144c0478477003a00e401a80331ad634b466b83b70262029c0a2500d87c22164472888b0a052aa66b98d6b1a5a12046b38d7b05da12b45544ff99ff2140a7ffc60d08260fa27b9c8110db612c63898f73101d12b6256852f09613f7602d8ffe937b0dc4131493f9a5a359c6bd82ed059626f242ec4b3096e40340c247dd812a24fc650400b80aa12e40d983e11fba217400588db0fba03ba824c24f1aed411e3648d769dbb3b741f0450fa04a2044179850f1af941162b681a8a05b16ec355493fa05a27ca492c925127e0dcc0d350419ace35941ce89df075239441b9895f19e2066c696503b86320d34142503583f20aa47b3cf67100940b6046891ca0570d1c142500991ca1f8a04ad009012940a62d7900b85f207ea801c44507a91d4601f87508987127c25084c31ad50b5616e82d506b13ffe8108edd10213fee36d87109fef18fc32e4fc7826205ba7dcc60d081e3ee27cac26d02053d961818fd9204a3b7680b88609cef177401f840b0ea311141e846eb888610f42a446938bc21a4a271c4e30a91143e27081848467121c6bd40959aea08cc04a44c38bae35ea18acf6500fd09fe0279020846716bc28782330dd6143c119860d042e359c6b2807f0fa6228441d88290986171c28782330f2235cc3068315042e359c03f87d3114220a441d87d5108e23843e688e710a635f46b28bab174e18ec2058d6b004a175c6bd8e7705e63afc1368edd1afe0e7c1518fff065a09046bc82bd0c8609fc7fd85c50ea21b7c1ac4edd804a098423b8f931db939de2d885af0e220cac3ae8395073e35fc3a587a8862b16bc2878233062a1bae6af804d1ced0c566b290470a1e08cc03f87d3114220a441d860d062a130e829905b064f09b4106832585e60caa18ac7d3114220a43e688e710a6171c28782330f2235cc3068bab174e18ec2058d6b004a175c6bd86dd0b8a190c32286471af20c9418a8ebf208a1c8c13684e309ce3ffc3ba8549072a14143a585610f610c5618a8358864b171c3a887010dfe0ddc23b868108620eda119c5af1ada013c119860f0c12182c6af8d7920561ca403c87d31142203482781f8846735b4119902b009e143c3948079064a357c2618d64864b35f4027872900f21f5442382171ace1f4c450882911c216bc28785c70b6235941928d6b1eaa1b2482d8d7904da1a5c10682f30e210c966b28d7d009e1ca403c87d5108e218c7ec8d43042e359c2d783e109661f4c45088290f9a239c429850f0b8e2eac5d385d71af640ec106826d20b60e747ff82a31af2090432186a704fe19f43a8874b06b21dcc09c8595031108ce6b6850f0b8e0c946b982331abe0c9c6b5804f0b8e35942618079003a3f7c222900b07a1130e2d787d3114220340fc826d04ea35e41ccc6c904f90c9e02780250bae01e42618d7a8467411c6b98d6d009e01cc1194325809e143c2e385af0e5201e43e687d50fa61f2c4738847114223943db8863120a203441d88290fc60f8425983251abe07e44a386dd1af6175c6b583991ea90c9682387290b8e35941928d7b0bae35ac7aa86b30d921b3c829905b1af235fc1368697041a1e3c17986eb064d0c962e386dd0e4e0bcc0ff83171a8640d40988d2d094214143828d7f057a0e7c192450f9aee174c6b58ef31aee174c6b585d11af6171c5d38d6d0a1e1704305902b082a127432083d31e1a1bfc3828d2d007e15bc1bd8cd7035e066c51a450f809e35dc2e98d6b0ba235ec2e385af0a1e35cc03f87d5108e218c8108d7d09871b742d787d50fa6211c4508863101a0f844a384b30972130c6af450f809e01cc5d38729082a1274320807907a63c3469687d5007e211c66b886307c212cc28785630352066c09689248bff012c2ff4f9389660fb27b9c84711c1236647388af0b6d1d7e47288d88bff00947fe819f00ed026e3af8aea812b35d404d85ff01291bc63218d788bff17fc6be86f11ace085c6af804d0c0a39de03e87d3114220340fc839904da18346b2827504fa35e2378c5ff1afa01fc3e988a1101a1bc46af88cd809a20463028f928de31e446b9807f0fa6228441487cd11ce214c30685dd17562e9c37882f31d7e) (ReplayFast.packedGroup 6 0x85c6af86070e52013c03a80970fa6405c818426f8606131478f9024812f013c00583f51ad635d41f785e10c76085c6af86071a86081469681310d661ca45d48ba500ea1f343e987cb11ce228447288c10f6e1f7c40688290fc6003481281f901220bcc18182ff060209bc13a8d7d1af21b343648d7f1aee125c01f8cd7012e093c155839507360cdc1a182bd107e051c476847710ea144c259816b0b0e117a24bcd771afe2e9c1e883d30862123c24e8d7b0e7e174432d801b0c7a3b3c09e41d58eda1c9203ecd6d03aa35d40058d7307e235ac2f083ef07f2328401c83d300fa357c303805b1ace125c2528d7b09aa18ec3058d7d096e0bec7b944d580160fbc047810b1aea1acc6b38d65073a40d44f58275205e0ec224bcd6700fa357c6ba8d6500b6125c3058edc892f359c03e8d5f1ae6002c1f88d6b1aea17841f78d650c0e016c31d84971a0609cc0fc880511ca208c349449780160fbc6ba8d7307e235ac2f08d2d07f2328401c83d307a215a45d3808f0242335c0d48327833625aa0eac1d51ad908162f0832683ab01f46af860700b6359c00583ef1aea35948198ca11076125c2dc85bb0bba35dc0ea8d0304e613540fc8807100a239c47288531046190428782051a5a04cc01a801b08ae35e4355823b050908162f08d6b0b8e081401783bc8a1f0e741518657055107566ba84970bba35dc2f08d6b00fa40cc650883b1abe359c6b2800b07de075409980350fba143c00d810b0242201c0488cd711ce00ac12784330fae02b20eacd75092e177c6bd85e10b7216f42e3883b00fa40cc6508d5f1ace359402d800b07de34b410282cb03aa35f440886db0b67203c379884711ad0756696805b09c2144c28a87270b32158417984af204a11b4402818111ca06c43fa81d5073a042c0ec449780fa40cc6508d5f1ace3594303805b00160fbc6ba84971a0609cc0fc880511ca208c26a86410c76039e30480e689ab042c088808f0066335a24bc07d2066328441d8d5f1ace359400583ef1aea2eac5d38497026600d43ee810b073a143c40288e5104616cc31d8609003635e405080f104ea3f0c15484d50d76126c6bf85a10a2d143e02d850e892f01f48198ca11076357c6b38d6500b6002c1f78d75092e2aa476ecd7d05f6403440841d5811e00440198cd7020206c41ce819b023a0752554c60b09c218ec28985150ac22aa436e86e1095d2aa639089498f3220f62c685a8892f34b46b38ba700723fac7ad808f1af60bb424b8121059606a466b819b12b120ee03e8d5f1ace359402d8d4305f240341db47d1849e10cc0564693822e190635985ff873a0aa22d9c6b30216048466b839d05520aac13a824f208e35e203ec00b0b6635cc1ee807c8b67002c6ba83f90b6501de6818d651aea359c00583ef07ea1ca408a8d6b00ea17843e688e70f6e1f7c03b83d30c8200fc6968cd702623f2203ecd651aea002c03e85e11ad60fd42d9c219194101f66ba800b043232841fa807d1ad50c9e24f864080fb35d400583ef0c1e086465087290c761acc6b3807d07a600fc66b811b00ea1f4c450883b10520e7419382a88a0f23e441e834280fb359c24f849d1a5a35ec165839d023e0cb403a807d107102563f2807d918e1f4203bc477093e12746968d7b02622522005cd75012a002c34980691a06018c650806d1a8601bc6af8047001e359403e8d73022a09cc03b85ff00fe0c0c3e687d50fa635f44738847114223044298893101a20a481885b30b5e18048258d791ad6102c1e8859b07a610c435986cd0d9211dc1548d7f1aee196c3c5850680fb3594207860d022a01f43e988a1101a40c43028cf71af91a4e036806300de328402380691a06357c6b38d4305f201dc6b2459b8c1a1a4a03bc11504e601fc7c281f4801702546ba8d6d00ee01846af805d1a063594139860700be350c08b859b001635ca2cdcd031a8606cc5d3841b0b35251e3cd83ae8b3706e44bd40e189863d6c6b540779aea025403b8ca101c2357c6b686070b3635940328d03008e0454818880511ca1f2c03c87291f8a35ca2cdc0e11a8635b46af8607008e166c6b984b907c2216447287cb1aca328448ac11f00fd217e06881588de306c4082459b99421ca4023807b1aca1f543e9811f108e2284431880d008e350c6b68fd91afa182c0708d5f0c0e0f84038902503f2251c6b2816704da170c13a8d790d5618e448a80f512f508ce2cd8506840b17842ef82331ad5039e22b8d7881c3085c03bcd6d00ee01846af86071ace017c6a182f900ba340c02382051ae612e407383e10106218442f88a1118e20343f281fd02e2038448e420580c2017402f841b01cf357c6b38d4305f2340c4e78d6504e640ec4d440779ace35b40238ca101ce35cc03b8d5f040a350c0328d03022601946b686071ae63284023807f0faa1f4c42388a110c620341f0902509660bcc8088182840b12e455440779942019c68181131ada32840738d7300d6350c25c80671a0601dc0028fcb0fca231c3e8807e80ef35b465080e700d6350c02380770faa211c43188932045039e02380e700d601946af8d030e52181c7d740e78e52359c0238d431dba357c6b38d430e52011c007801700ce340c08981b300ee1f343e780e711ce236c42987f7040a05640cc903703a90abe2ee86430d9219fa102c4c32079)) (q (ReplayFast.packedGroup 6 0x100c3ea8847117e186c09d85af03ae18aa482c8e1117e0014179830f1afa17dc784425b800a100c2fc804f04b5067e0cf80050c3e089c46bc06f1d812326010807a918335ec1308d7e83b3184c1f6419f800a328400584f90c3e35b42118879044e013c00285f908062304696802100f6067c3ea9021108e35f445f81d89183001420189f11a8601ac1868efa910b12e41f04879800a187c115483b8d8618a23fbc06d07cd1fd624f85128fbf221447188988fb717ec81847d380d20fb23c7c5cd0bea1ae4312400b801635ca3b6c11b00f11b862e581a48cbf1ae40eb86111af1096e0cf83e083b3186418781d71dca18942e58d7a827704ec0ebc0050d661afc36186b91aee35fc6bc81458c863e7209dc6290009002e002861f044e002c6a1806b0276186c26f83ec8277001430f822b0016350c1138ca11ada197c210865f009e00141fd85f9061a01ac5d58ba7033e0f84259818503060064009812f026604e409d81b11a5a008403d87cd0faa1f3c473884711b61f7c45f87f7023e051428885990b1e075c0ec819b0746335c6bf85a10a9210f421785bb07a905160028bab174e11dc24e83bf028a051c6bd819903360af42e58cd7066e189406d86bf06e235dc12d83588cbf0014261c3fb13e501f608f80788017328402580050c3e089c00583ef00fa01bc30d84091ad6009403d87d5108e22fc2618d7d09c713741f644c3800a17dc7f043158c861d2c33d407d80160fbc650804b000a187c11582271ada10842fc819f1fb20f846be84b30c320c3c3938ee50e4a16f43708d7b0b96130c00285f9033e0f842598bab174e01f4021851107aa16347dd8549087a10ec7ef8d7700f61afc03bc7d51f421892005cca1000a187c115822700160bcc18a8076898b3e843ea4315809600142fc83fb033e3f641f08d7d096618647728d7b0b960c54261cd2d00423f5a18ac07d0a25067e00283fb10b223943e5891481cf1afc312407d800a0fec23b849f098635ac01283bb033e01ea005c00b00ef3fd46b6400b809600141fd89cf061e0ccc0ff8d7d13be26a47ec8295062900166ba80770c1a002c1f7800509b23282002cd7500ee183400583ef0cbe001403e804d1aea01dc306800b07de2eac5d383031afa13146b983ff1ad617842cd86b31aca039c007806907a60f446818569022a09cc3b683e509ce138a3b6c43d0876335c7ef8d770e5301d412787d3054e22844144699901e16dc42388b28d271834320c3ef07d1124e0368fb8800b00146b2430189261522002cd7500ee183400583ef0c8235f41808d73000a197e7378d42800b01f4026860503f6202c46387e5100a23943e58077097605c40b781b1000a01d408581150236340c66b80691f490c0603e804d0c8235f430281fb1aea1ca440288e50f9601f402683008c83002c1f78d7500ee183403e804d0cb6350c07380691a0609cc0fa88051016239446387cb0fca190232dc06d09d60faa320c00b00fa01346ba80770c1a0fbc07380691a06045403a800502de12cc1f244c59aea01dc30684c5001501f66ba80770c1a002c1f7807d1abd17462b484aa89b3018c1f444c587de33da073c07700160fbc7718d7480fb01bc1f4407780ee328403e82211ae901f66b6807d00ee328402e8d031aea039c6b2807d00ee32840308d5f00be350c6b382f91ada181c02e8d03008e35d413983b7101e211c47084d91afa0c7426284571af217442ef86351d1635ec3ae8ffa8ba3002c1f78d750c761c4c54386d90d3a171226cc07d008e35b403b8ca100be350c0308d5f076e203c423890500ba340c6ba84d90bbe177431a8d7b1aee115c6bc8e8b0eba1da46bf839f0d821cfc3c744d980fa01dc65080471ada017c6a180611abe0edc40288e510460174681827300160fbc6ba863b08ae35e436686c91afe35dc08b887880ef01f40238d6d001635d41fc83f51ae635ac39482051a5a01dc2f9860f0c12182c6af8d791afa359413a81b703f2350c402806511ca340c3e58097822a01d203bcd6d00160fd46b583f91ae601f46ba82051a5a1ca40238077042e35946af8607012e35f40db8d4300ca340c08a9031092f201447287cb00e907568248cd6812f01f4023800b1ada0fe46b983f51ad635d41f785e10c7601dc6b282171abe181c00783d3091e0f442b48fe91af6025c6bf86070d6610c43948bab174e125c81281f905e609d46bc86c91aee174439f864119ae10f42a484d903a9190608d824f00ea197c3e6863d91ce230224bc729092d025e35984310bc22eac36686cf1af235dc13a863f0ba207e4403880f11ce211c46088af119219742db8699049e1b643ae8cd70e42171421e84d91c8d01de0058d6d07f235cc03e8047206601ac03380771a8501f66b6800b1aea01f404b8d7307f20884650450f91ca1f6a04bcd750442025a26ac24f0ba610cc7fb40979aca35d4650804f0e52025c2f9860f0c12357c6bc827503f2125e40288e50f960c0608f8074836f013c098826e812f32846b2811f1aca328404b8d7500160fbc1fa8d6b0bc2085c6af86070c761acc394804f17562e9c03a87d311422034414903103f2340c13a8d790d9a1b246bf8d7707460aac1278cd7007e0f441e98569087a123c18081b70a910e6e7b382a68603181c81281f905e609b40bf82ff8032042204bc11f1aea) (ReplayFast.packedGroup 6 0xf84509886109e6228430c88bd1ae9068e07080050c3e35b46b983f713e610746af80911aca04cc0d18861114222f400283f713e617e40058bab174e08cc37090130c52171c0468d7b1aee1acc361891d094a35fc14c82611365068e0058061000a0fdc2fc83e1204212cc6be8169862e0612070c00b012200146b685f901c2068c1f783f31ad6127c78b8f5b0bce1bc46a1851714121edc6af831d1aee002c7f58d7b000a187c6b286bf143e188c36b879f116a289447286ed100a271c7f2833102d235f218ec00b012200d46b681a307de00141f98d6b093e3d6c2f385170f6e357c289858b09663c5c2b186f11a862eac5d38d6705f22a1c4ec880b063a231c26987e5203e15240b7842d0fbf04bc00d47b79aee002c002861f042a359c6b286bf143e1b5c3d2874f873a27aa378c03500be023c352c1331e5e006c063857108fb10b422641a381c211f46af8d6513e600142fc800b0c4e021404688b5123a23940d188051a0607e41368291052a040c4cf89eb013e02644de447d801611f432fc2151acd11f66b2847d1a86002c4f980e1000a17e4313808d116a22ec48e88e5118e216441c83e11fb235f409d84c1896627643928167203a261a23ec00b01c200140998d65046701844f985f90c4e023445a88bb123a2394463885910720f84259818502770bcc0ff832b052a26ca070c00b000a171c2e680e0812300146b6809107ee11f46af813b1a5a17e400582330907350c25c826f89820f82119c65f1afa3594188800507ee17e4005826f114221841f084b30e4a1a946bc86110ed23b946bf8d7b090608ca352cf0b04ea3daa32fc00b000a0fdc2fc9021098321844508d6504df22f440689f30c5207e40468299123908ce00283f70bf220ec45d88c7111e08ca0b4c1f904da09d46bc86110ed2136c7de4091800a002c6b98d6d01220fcc6b58feb1af6172c1f7847d1abe34b42fc8d650982350c098826f1afa05a4681827303f2203c42388bf0cbe188a0b4c00b007201740b4808e8983002c6b280051fd635ec2e5803900be023c0b48d0304e607e44078847117e188c35f8d770bce1d440944169801600e46968ba70242335c0cd816912d5125630889f0890b09d435c8f6c812335cc23e8d5f1a5a35b400580050bf212146a1813113e6021420b808d1ad624742e6802f034a22dc45a88e711ca1edc40281a3001a07e468180911f2912160058d65000a17e402f84851af6172c0d288b511ca201442c81fb03f20f84179826d04e612cc68181850032040c04689f2890b002c02f80050bf23fac4f98d6b011a173448e81a5116a23944028859034607ec0fc83e11a060bcc13684b3030a0064081447d8276085400541418b621c3a09dcd6d028235cc002813b065b187c112413b800a359c1fb8d2d0bf20cb46be861908fa350c25c83e110c2228445e813b1ac911f66968d67065a35f430c800b00c200141fb85f9120a0c5c1368d65078235ac01c813b116e22d447388e511a621641f084b30306075c23e8d7908ae340c07c808f01ba1d3a23ec0051ace34b423e8d7b05da172c1658483138a2704379869d0db217141e2893e88fb1b747f886a50e550f060178f351d4239ba196c00507ee002c25b902110c2216445088e5117a222c2818477090612046bd8d6b0bd600e41e9832d1a8604c47ed432d88ee002c01c80050bf22e9c04680dd10f2404c66b8d7703363bc424a89068283050417bcd2d1ace002c0028d6d07e635ac7f58d7b05960bb44e34169a08a06a42b883ce828313e46b38d2d000a35b42fc8ba9174a05a44bd8d6b0b9a05046af82c5034a00bc45b88b511ce2394429885907720eec1f0848508fa0bd62c084290a561f7c26542c5902208c67b48626828334b40b48d4312f635ac6b38d6d005e00142e685f917522e946b283c11afa189c45b88b51176239c47288c7115e214c3db885910720ee41dd83e10aaa10a423e84c10a5622744558843073a0cac19682f505ee1c2c16281410686003411885b68783001430f84e107821864378497b80163fac20b893e82d3359c6968d6d00163b3c6af806102c635b40058ba71aca05a46818117036606e44bd808d121105a60058d2d1ace3b3c6af8d65026200142fc89f3082e02340b44ecf800a002c5438f33101e35ec4238feb117e35ac460c5cd03491bc601780050b9a17e431388b711ce214c1dd8487118105a66b585cd005e05a43788d7d0c323be41418d790d72189445b88b511ce2394429885907760f8424384b311811bc617e8fec82d300142e682f3040e07fc7f68d7d1d9e231c3f286f102d13b3e00285f911763b060eb8624924b34b45d38cd70336047449246858ae21a1267bc61719ed21f6476887c9cdf17347f7425b8606096a6bac043000a189c80985c70b9635dc6bd86dd094a3fc41ea86670dfd002e0058d64833f17dc0cf4ca184f207e2554c5cb0c4d2a1e2fd900a90f300fc43c49f18ed21c82086c10d00f1241603583171df1230639386dd1af521e600285f9034a404c2e390031aed14162f2850484b717ec0fd880f108e067e45f88e11e11002e43c8ca10016067c002861f044e001420189150966096c6b6806f000a100c5d58ba70faa211c44988bf120a3afc4f88d7d0bee189c31490130a06171c2e586b30d8635dc23b88c093e312cc12d8d6d000a)))) (q (q (q (ReplayFast.packedGroup 6 0x16c6af82150346021c00280551a06048466b904100a1001609d8d6d0016014402f800507ee0fcc6b98d6b037a127c1e78f5b0bce1a920d1c00b027635b4048805b1abe08546b38d6500a2017c002808f007200d40198d6b07e60e7449240dd827635b404880551a06002c06e812119ae021c046805b1abe08540289041027635b41ee809081bb04ec6b6809100b6357c0058d65042a359c02880551a060e7400285f900be08c404783ef01ba35cc0d18417034a35ac45c88bb1d46236c4638431104e20e413381850032040c13682831af21ae415482a5023a09047e68cd684cf04ec6b6809100b6357c0058d65042a359c1ce832484630044009810303fe061206ec13b00160234002861f09f2107406e891c837b04ec17b419f8d661a9a09dc13b0016014402f8ed30276002c028805f000a357c1f383e909be139427485b90c2635cc6bc819f1a0606f46b581d787fa27ca0eac0f1003506f600580511af204ec02f80050c3e2e9c5d5803909ea0f4404785691aca04842a486b919ae10ec6bb86d104b6093c4ce419f8016014400285fb00be2e9c5d5805304f207e44078805108e239445f88231e6a35ac01c84f507a2023c2b4810b0a92359421e843b0d720754153416b87fa0f0209dc00b00a210446b9816b1abe08546b3819f026600d430d813b000a10346b585cd07de017c76183ed1afa12cc2fb86270f6a22ec19488c7057a223c77a815c833f002c2088d7302d6357c30d8005081a35ac1f7805100be34b4240832b10a6239c44684c082d700142fd813b001610346b585cd082235cc1f780511d8635f40cf8035026605ac0de84b31d4e11dc23f815d1af60af41718d670f6a0ca20dec0510266002c01a813b000a10346b585cd07de017c0c286271dbe22ec23b88c702ba20e415e83310652359a0b5c0050b9a05aa0cfc0050bf6002c2068d6b082235cc1f783c11a5905ae2fd823103f504ee002800b081a35ac2088d7307de014402f8ba705e604ec6af861b1d7e022c76183ed1afa13a42fb83c11a5a04cc766801b01f606f209dc3ef001610446b9840d1ad600140288ec31afa0bec6b385fb05e6173402f813b1a5a00d40998efb0966189c45d88c7111e140c23b847f0f6d04ee0288ec31afa0fbc00584111ae610346b580050bf6173402f84810656215442988a111ce22c445e888d0c42140c259870b07da4014309868b1af10146005816b00c2350c13380591ada186c1f4800503ae359c005816b1a86099c0288d0300b235b430d800900c20fbc208840d1ae635ac2e6813b07da12cc7538477090234b401a808d04d635f42fb87b5033e0ca442382bd0fce05740b680190b6109ae0b58d4300b235b40eb84e68277350c13380591ada002c0eb8d67082235cc1f7816b05fa04ec6be426783ae002c0b5806101220c7430d864084b7099c1a3826a83af002c10a816b9a86357c378816b1a06001402b8091001612ec2068d6b0b9a0fbc2fd8d6504e608c40fc416b8016001402b8091097610346b585cd07de018c2fd8d65090a35e40b5861307da35f4259825a82d7015c0488005001612ec2068d6b0b9a0fbc2fd80630ea234b401a8d650cbe35cc30b81d707da189425988b7116a239c47288530fc620140fc826d0fca04240d887df02d51f960058035000a173400c809919ae00ac1dd8ffd08ee1ede80c8d7a8ea3015c048800b097610346b580050cbe35cc1f7832b10aa22844068f8d00ae024400584bb081a35ac32f8d73000a0fbc1958855114222f42e685fb060635f430b8ec11ac916c60d881008977002c02b809100c612ec1818d7d0c2e0fa225dc0570122197c6b984bb0016018c00285fb1f1a35944078847117e23841f480050c2e184c6be8d790d721c4c2d886228cbf002c02b8091000a17ec1378d7d060635947c6880f108e22fc00581a3000a188c35c865f1af112ee25d800a8de3350c6af8d6705f200147c6880511ca20d481c431d863a35cc6a18091001600146b386f11abe17ec17c8f8d101e211c44988bf1e6a189c6b585c7081a13d423b8503097712cc25d8fcf1af91bc60028d67063a35cc6a1800b0de217dc25d82fd0f6a067c1948847057a1f9c7e3816f1a5a04bc01a815d08ee140c4478891118e228445d88df1e111bc66be8091063a35cc273c13b1acd13067c98502865700bc737413b800a359430d800b13e60234206891d1ad6173419584c10bea35e409d84e7111e231c0eb86f0827707fc09d89b310720a6446386f1917618aa260c0051a86002c6b289f3011a247430f8f351176231c41c888f0276139c6bc86b9143e1304368850308ee11fc2828d7a89cf1da47de87250dba12cc7fc432b800a002c4f9840d1ad617346b2808d123a186c031861f174e35fc1cf86c3143e18ac36a88bb118e20e419582f31d7e0a0c68183ed09ce038c0df8986863b002c0488005034609bc6be85f70cbe35e418e8d5f090a359232fc41109e7018c241c61307d10c7620880631da509be20884dd1f9d09862f3875084671fb41a188ab108505a609981688347002c00285cb0b9a35ec7f58d6a81c3211c4074091800a35b40708d7307ee002c04885f90346120c119800507ee002c2fc805f026621741374233800a07cc19641a38016357c32f80e1000a187c6b68d7307ee27cc20e8d5f012217e40d18d430972) (ReplayFast.packedGroup 6 0x1d127edc5651fb540361be900ca03f0324226501988da04f280bc0f705093f6e3cf8fdaa0271e7c2d650118d1a1d92806c5671e59402e1b6855f0c9e1d1a174c1e305d1401e23484eea00b03147525003818a069a800c42908bd3fe6314844c9fdf019c00d4fed8d1e232a7f0c05d02113f6e3398eb49faf23cc3ba859c9197232c3b24f8d8e5e1c341568f8c9f9f18443904fcb8c2e0f927e4ce6508b13f162c28fb988523e827d7c6970ec93e8e2df863a9d333a641684fa18eca399422f4f958f3a0eba7c9c15303551dce3b989008d171a2c4804f8d908a1d9a248c4910a913e1e2b3889a9eef1c343b142c3858606727bac537094d3d9e2c58f669ee70d8c2aa80ab1ee3050c0ce4f6d81f2214a7b5c79d1d793d9e28485a69ecb03e4144487b904221ea7aac88912013cd63b988f29e6323c43ab84389e5b03143774f29847219ea727c5e50e02170c33d432f865e393a791c65915d135160ff82849947159c7564c9d8ace1bba64dcd45193a016c02c8c9a993b3514651805719393516025804d009e351278fc5db0051224648680ed1211104e20988908fc32ea416487e0812f012404b4f1992f63dd403f4831826600ec4184e5f80ca397a787c60703f13c26014811b1eed3bfe09a82ba85ff019c24d418980ca0bfc0c44ef98046046c7bb8e529deb164c7934ef189360a0c0be8108868709ec40e83429dbf16342404edd80d2120a769c03d02593b3e2fd86269d83170c3824ebf86e60ea2753ca1f144a1dec5134ea38b82409a0edc2c703b535b62f78d6c9d43044c03a4e6d8bb20b347364e838b26397273dc12b01b139be36f82ba9cdb0784735c8011fa201d2734c03f079d394e2e780289c9717bc02283d49c8f027478a4d7f80fe23b67e888ec9afb17e41fd80231af7173c03b4d79847e0d62325c64b047d35de2e185bb0e0935d62e785f50d7223e4014410d803e01240864d73823201fa204c4df081221026b6c04507a501de03b807889af135c2688548828f051c0f04915917a3f4448a4d6b917a359e7e8807e9acb17346964d5f893e3c5a6a1c5db1fdd2136021884c9a5b0eec1dc855508ce1b9e21c87570dcd340e300900699af0c7c19b4ba985922ea2667c06d1dc52eae2ed83b8975317640f04ba788560c925d2c60d05e11f8677f8328828f1f840a34ba380f23e140fc4a8780a61abc81849f187723a8431249bd8242023a014c0290492077a4bdc02f058e07824b3c057201524fe26f8892924f21fc37845ff9ede17fa492c2a71ee216ba491c0c9089524161fb89f291f33b9c45b862491db22f42d748e78a6e1692472c0310bb63fbc16388570f7a0782471c19b1245238602d8607200d237e02982730bf640d246ec033011d225e304889691b7015c54382f920191f863f087fe906312840ae445190620c12225c44b0a62114242cc76910b122a635688d309ea006445448d38c0e016c3568f9503f1126e141861504190c0624d8300910b016444248d1847a1712463c5bf0cf52176308885c917f159413548bb868e1bba459c05f1f850c2e18581849163165472e48af8b9a189a455c563088d22a61798184892b1b7424a48a18072227e2f083d0913b14e42d4489b86e606aa44cc2b10279225e366863a912b0ad409e47b98ae206a2315c563089218a629c85a48bd70f441e785eb095516be31585af0c51009e098802701261ee2426c4a51099224e03183e69123018c41f488f8b2a06fa446c42d0145222e5d08ba30a911f6e02987da90f317ec0fc486f8b9a1892436c5dd0c7521ae2e5862a90c302cc00d485d9d1a1c8242dce8b1e752166746849490ab1e941d848538b1e3972427c5670351211e17981829087279c4c181c312cd210630d83ea907f18341f5483b8e5a394a41cc04b1f0d20b63968f22904f064473544858bf61212073c5c901cd0b162fd82c4901f0dac66748058e76391a3f7c36b1cd905a603581688fdb0fdc37047e780921f6a26ac6b709a91f9602b90288fc7016c7b243b780b60eda3efc1351f451f5e3968f288fab1cd479847598eb23c823e4c5e11ea91ede2b88e828e931cb43a4419d831a06720dac18f03691d9e39787668ec71cbc3b147618e5e1d823dac72d0f911d1639687448e8f1cb43a347658e5e1d92195c3fd06551ece42787ee8d1722ac3454775915622a23b9c8ab10dd1dbe42387d48eb72284430475791a221b23aac8e31059197e476865e8cb723b432d475391da21aa352c8f90d491d4646388dc8e17239c3eb400d91ca00322dbc8b30b6d14ae44f852a8de3226429546e7913614aa352c8950a551a2e44e852a8cbf225c295434390820d0a32dc83f068500363d9800c8c9b1d2c2f290008c83170c33e4621832241122d8c61307c9140e2848f0e89eb016c812427f87f209fa274c73910b5128e2ea84a289cf1cd478c44e58322392a09ec1950279130639c86e689771cdc3b744818e6e1dca1e0c7370ee9069e0c881a6835306440d441af832206ba192c73b0c990c7639a875685ef1cd43aa426b8e6a1d4a0dfc193037d06e60c981b884cf1cd43ad423186da39a20dec6170cb5068e39b8f2c827701bc75f40dd8ade39ea048c11d00a3066c493400581ba0014005808d011604ec6b6809100a2359402a8d0300be247408e8cd701323e940ba801a800b002c09d8d6d0122)) (q (ReplayFast.packedGroup 6 0x14d4226811b049e01cc1a4835304d204b4498413b823604ec85d801d0946175401488011fa2102c02780748817175401488011fa2046c00e840b07de01d4024870a8817175401488011fa21ff43ec811b049e3c240868007015a42fc5b38c2d08163b72394cc2d07f2311a385cb671dba30b2251c24f06920d4c1348547032a14d40cb80051dee113c25146d9832e064c14181088d2b00e401b844f167e128e85f899682770d4c09d828904da42ec1a48269032e064c34a870b003a1b6435b84a315e600e401b8b31167e2c942e982a703be18f6773882489471adc12782a7104a18f477384d509461ca4022803915f11ca65818037173d1b662a3853516862c341278039089e3074219808712611a561a9813b050e0a2413690bb003a1b6459f86950baa077c3fe8f6f0e520a9c35b8c528e530d4c85b82888db30d4c09d8287051242ec0cb81930db21c2e08581008db3065c0ca8ef704da007436c870b0d6e1f44394880490530c347db480596620fd441447d18d6e065c0ca8ef700f21f343e78eb31ede2012385c26d16863074127821318e21afc20089248db3065c0ca8ef7000e1b6403f87cd0f9e3acc3858f6f118a2d0c3e88c1c918b1adc402c2a7049e2cc42e990bf07711b6602783ef1052201436c8c3890530fbc36c8b34900b1adc12782a7104a18f426a8c0b0db3186c1784695803a151c29e85350a862cfc5928bb302361adc34a82a710523f446b9807507de013c36c413b918a04ec00246d985e2222a34ac5f30c36183c5d08bad009e17241fd8076898b131403c413b8276296c1a4835304d242ec4628b6d0d6e2cfc0cb819309461ff47b78baf0d2a042457a469582760d241a98269217623145b68b3f0d6e128c3fe88c31ede2ebc26a8a5b032e064c34a810916c11a5608d8b3f2176010c0cb819302120d241a9826903222d4409188e28277296c1a4835304d242ec4628b6d167e14d429e85470a86201400e8b2515e617540ef87f90d5a04ec594865d809a340a09dc63f0d6e2c942ea801d03be1ff4461865d1dce22dc3fc900902762cf43078217041a42fc5978b2506920d3c02185e1163a0b9c2e282c70db2295445685fd0d2a2d2c38c8a68827717d431283ef08020fec2018b31166a2cec0218409108204ec58e8b2109660bcc7e3c04b1f8d296e1a4835304d242ec4628b6d167e296c59285d500721adc31f801d2172077a52dc5350a8e42ec01c844f06920d4c13488c516da1adc31f8b3f14b6175425190b98ffa230c85f865c975f09dc08882a694b700e40cb8193173e10cc52d8277010e03fc5aa4b6d967e2ecc5a1801d094620047e88baf00722c342a3853d0a6a150c0cb8193012e04245b64baf9686151c29a844f183a2e1e2198996918b42ec1a4835304d2151c0ca81910a6a065c77b8041089e231460e8b43171210cc1278a2f833628ba462c5350a8e065c0ca8ef7089e42ec1a4835304d2010401b801d03d22cdc4628197032a3bdc6074b77898a35ca462c24f032210cc2e984d514b628bc53088c504ea3ba41dc83bd02862ddc57b821308022e1a59fcbaf21722cfa5d7c249049e2eba862d0c504ee09cc5e850c58a8e14f429a854316ae09d45b650c3832e064c08450c1832e064c0848e9f04da042c5d14f859f0a01e285fcb370866303a47cc8f90f7542f677388b70c4542ee0ca8197003542e61258b24a16f042c74f50b5832e064c03f80970216040458d47d58ad60dec3ea46638cc619b42e250b384061872858c73b0c921522857c56d014202642a4834b0ddd42b6752803b20f142ae0e8890682f705d40bd801aa15315f4397818d0aa6197a853c54f20ad429633586610b89428e37a86fb0b89426611780e5213105f62c9817d1e4d42862bc857d1585427e2e085b90e094276212841f0c1a0fb284dc7c3110d4266148909787221a5c731509582f206e2849cdef19760fd46ff509183fe0a2a847c49f08914236040812aa1170e0418e47498ab63cc43a447f387261fca82dc57320b541e62b99078a1130d7c1479088a02f0d1c10090168faf153c7eb87d6a11308bc12a50878f32421635183c08d1710a4345508388f21a92829c655053a414a840c5e303e141fe14e865720a541f60638ea4a0f715942c687950b5141e61c081aaa0ef029421c5075818e06a2834c56520d1203e1178291101d41ce238813ca0e30dd43d183aea0cb16241c9870d20c921fe43f88ee8ecb0e4c2c48764a0df16441e0483b8d1a20ec808506d81da21ee13d887b08bd23d61b48f730dda1ecc47a8748a0d71e8c18e8eb51d831794760867ea0d31e8c75a50678ab61d1a419c36f075d1d9e4198766a0cb059c3b387f38fe606d2831c79d10790afe15f819ca0c3158c4a44f678ac23d9a82fc0c71d5d4176117829304a91d2632c855b0e91416e1c08eb4a0b3156c3eb5057885210e2829c78320a541562c585a88e9b17943a65053870e414634685851195413e2c6877690ff21fc245504d8cde19942e2504b870e1d8a808c585202141261b386ed0e89411e19983a89fb70dfc7ed50458ac6169281cc0c1207141062c38393202140f6307863aa0771a3c3b25039816a006a81bc0c90cf23fe2819c539089940be2f383d29cf339e43a250298a7e1132813c8330ec54096064812ca04710a421a50218f3216b274cc3671d32) (ReplayFast.packedGroup 6 0xd240c8834f006a021c5c182e70d2a0b1c51680a71259102e59b824900090abe32185aa82ab06540cb815483b70d4c49241558072006a09dcb3717c6047409d8007032a065c043801a82773a7c5e18b37000e2f8c1a981950692065c1428b6704e6006c01b8263000a0924495400786a6065c0c98155185a04ec6298007050e04240a0c45716cd001e5838155185a013c24a8be302822cdc0038c4b032a065c15780050492085c5fc81db0036013c205804307ea303a0edcbf9170639ac0ed440b849201e478487cd0bb63b9c60781db12750abe0038213189504ee326813b0c86001c0aa8c4b0d9218243558b07185a013c24a8353055e0a142058bc2855f04ec0038c4b06a60d24157821304c519360038c4b02760fbc2cd4495832a065c24a8ef711d90abe2ee82ae8b3717743648f3a855f1b241578f490c1206540cb801b078618ea0aac007189624cc09d8353069217740aa86430d92084c131867f0b363d220aac933042e1a4c0aa440f988e0ffc60741559dc618e45f18b070282151c29a8ef308920d240aa83ab166e2fe403f81910f9e3dbc6298c610d760e7c5188abd01560aaa0aacb071dc6103c2a385351de611240cb8195003600745f1813b0a86250c5988b3b12621f347598ffd168e1d2c3268e4f02aa12a24a1cb071de624cc5f18c0f12621f347738f1f0426001249bc2630d0124ce5838b3712661a4c49b493b80862e0a24bc04d092e340a49bcbe3028224cc09d85dd0a8e0d4c0ca83490a6a065c49b84491276190c364867f04c6079400d493b803e2f0c02680790f961ab46818c52926f3bcc499c007189524be22b8b56924b0a1c86148ed803e009459848c5873a0e8c60344c5898a1fb4497829312851fb614782971265131649584c51275138e763867c898b0a7449b449b8bba3e8c33f44958046007c592415f8c121a9a003cb07032e065400384091dee057c1f78be307f62cdc7ef8005185a394c76e880116ce3f4404b415f800e06540cb815f1dee10265838401181d057e0038be3160e100c20083fb0282303c6238b371fbe314c0028c2d0d72092472987fd10023dbc7e882a704ea2f0c204810d89462e52056d0bd1ca5001e59b861f032a065c0868ef7000e10844f940078a8e14d40cb8195021a3bdc224813b0bd202b400d80070c86079433f400797c6001c5838141021a065c0ca8ef7188e314c60786b909c504365f18b070282001c0af849b000a394c6ba84c510023f440868c5282bf013c77c8004815b2f8c583800702761acc0a080ad092a057c24d802b0009126e30f85470a7a14d42a1888b1df235d40268049009630e45df8b651726126c186822a8a0b302c0158b9e82bf05040ca81971dee303c00f8c2d0bf2013c0af4495800e125462344c59df235d4026804918d22f1c36c8b6a892b04ec5f18007160e02b40a086b3092a001409d8be3160e001c05684c50d6605040ca81971dee138c60e8f0b003e1412271c01f09c6141645e8fd1094623145ca44e38f1e21bc2f985f709c6320a262c6b3028223b4086c01f021a01e4026804b118a2e3c36c8b52892b09247298ef90ffa01240258f6f054e09b446290c316a502b60a086b3167602b424a8b25004613147e888bd0d6616ba262c0790096131224ac0ad032a065c2f48ef700362cc400e8041163a125425184c5918a2c8224ac7cd1fa23acc45e8fff0f1e21bc5a38b430bee17ec3218b4b16521b747c440ad832a065c59a80ad0bf2013c77b8b31004a057e262886e8283046c59b40ad964a2cd4015c04f1af9001e0158b0717c604ec0038b3116ee16bc78586b30d86307461486431ae61f2c7a6875f015a302c30983ed028a1a9c2598c250eba17dc0a08804815b17e413f87ed02d6309461084b30929001e5f1813b06a606541a481971dee098c59b85e702be394c0568ee7000e22dc36185ae82bf065c0ca8ef7000902b62e78e531dda2012003c11b003e09247298ef91aea1ff44008ee7000e013c02687d91fa222dc05685af08621acc33f815f0c8630e2015cbe3005604ea18ac3150c2a18445eb4315990618645e8415f82be184c30b8c8282d7013c1f0415f89f214f42a1819707da057c5eb84f119062d2c778810d16e1057e0af81450a09057e6b98b4c805717340ca8191062a189c0b588b7117a3acc7738fd112622bcc57b802b1e3e0eec7fe8af908ee2c4402082e502bd0c562f985f50bee0c543e688b7124a24c42d7864316261acc3618f9d162d0c560ca81971d663b9c19583150b5e22f47e8893115e62bdc78f8af90082006a498c0251ae642d2492cb0d0a0b35cc5a143158bf617dc2fa85f30b9a1acc3618315161a2c4c0a28b16862b009482183b9077610c423b831518fe32240a28c8c862b17942828c83062a3242282c5e50dba14146438bdb11c7190c7c448c5832a064c26f8180900b17dc313464d8e960d4c1a4864d0e0607b413147d18b7e1a0a385c5dd0d9218ea09dcbe30276313a251c04b00e904ee1a4835304d242ec09d8b070946093c0c88039006a1c2c5bd819b12a91c2e29a85470072113c1278b868d2b064451744a38a8e14d434a8af2827704ec59b440b8c0e430203bc04f0d7e17241fd85f900ed04ee09d811b049e42ec00e840b217e312c02286bf000a394c3fe88011ede3f44153826d2186025c5b3440b8a8e))) (q (q (ReplayFast.packedGroup 6 0x3c0038c4f00561774382800f177e2f440ed892e8d2701f40078007189e00ac2ee84090d261c1632186c90c12171403fc07f0db3190c0a2c3490a6a1a9c0a2874a8d2707cc00e800f03b62d9c22ac04d03e60454207c0790f961ab44984409801e001c01f8093981e0fd4616407d801e001c015807d0f2200ec01f8c0f170600fc207804d007a007446487cd1d6600146a18c4680ff19ec067867c80fb00ac03e8bc300fe085c0078007007e00ec01e80928317176c4bd4093981e2e0c0028bf911ca311a03fc00f0f2101f60078693005701cc627809300560fbc1308409189500ae625809300e6313c0c88197005600740128023062a062a015c02b012601f403f8455145e00fc607407f808e01bc03f407d805601f436c804700ff01a45f1807f17851b6603e8455978601345f185fb218201fe5b381151f0a1f9a03ec02b00fe1b64085806f08aa22f47e8807b1d3e01f236cc06f0db22f8c282c11516cd01fe0158a2f012600f46b5806f00e6313c0c8807f0f9a3acc773850508aa1b6400287bb048239ea22acc530f1e2f8a03ec04916cd00ae0498073189e00ac5f1807d003a00940118021108e06440cb80db04be2e7c5ba85e704c20f5424f84228317036c12f800a80fb01cc6278191032e01f40c5810b01aa034c282824104be215c22a800a831701f40528c4f0322065c616804f00f21f347598ee70a0a036c12087bb0316296a282c4310e6101f66278643001e1c142828431018601f47598731961a0c52382c03d007e003c05285470a7a14d42a18241018201f47598ee70f76222c5cf811f031501f638287cd00f91c160cb8193009e01340248bbf16ca0a0c07f4505807a00ec01f80a50322064c06c810b0a0a1f3403c804f009a012c6058b7f17422efc5c985cd1e3220a45fa4505989e3b9c3828b7b0a0a2e7c35985cf03c219fc16685e518411c167738eb3189e17341dd847703162dfc5d08fff03c230f415e85e500fe1c1433f8fd10dba1acc45e8c410bee21ba0c5c5cd0316013c2fc80790f963d341f08a690e621ccc45644558f7a1eea015c09300562f8c0858115185a314c2fc8c4f03221ae422a83151f56036400e803f007a09045cf85cf11f111562fc804f014a062c0c980250f1e173445b88b51d663d341dc83e1086211542298fab1aca003c7d28aee8057024c3f18be3118200ac61c85f50d7222146b5878e910b313c0ca8197181600fc00d8885008e35ea015c0a5189e062c0c88197009e17e403c87cd0f963f447598ee71e9a22f41f0802b15e22c0c5348c1d11da11143dd824101b529a62c085cd14d20ee2581caf10b0202940c5803f007a30745d985cd175629a62148d2c8057313c35c878f0056296c01f803d0a09296e18a8191032e036c12f80049183313c0ca8197003a009401188ed110a115c7f788c0910b151c0c8853d0a6a150c0cb888b110a302a476c191032e30744428bb2918306440cb8b61110a2d523f1c7e317c52216222825f01b51f8e5e180930fc6314a423c9f3088a10823f1c04d189e06440cb86b91a0612141cd880d0b9a09047e88079003a1a5606d8315888a303a049c31501261936003835300ce0a1c34a4093908e313c3218007062a01940338093160623043268c3517962e643f18a5b18ed193604983151606001c0328047001e0554534880d1fa21d6c03c88ed003e008459a8b21163a19342fc8885167529a60498315108e2c0c4608c4f0c86001c032806714b629a45df8b931fca3102534c007062a01940338bc3172a1f8c62e48c1800e019c023826d118230d45df8a6910f12306003804702aa230459e8bcb003e181c5d148c1800e011c0aa88c094d305546b3880c91832cdc5e1801f1f0a21e2423cc4f000e0c54365884701ee14f429a85a914d1211e18a869580e61a5218ac093062a30b23a5c53d069e150c260874b09010c560498007008e055462583fb108e2cdc00f80790f963f447a688bd16ce001c0358457172a011c7ec88c103e60c546278c0f18a631743218ff10dc2315a423c847003e2cda423c073000e01c42fc83fb008e05540c980790f961ab47a683e109662c445ab884709e92c461fd8007008e055403c87cb0d5a2f8c3ed8bc2961b17341dc4b03985a0fec62540ef96aa115c5d94093800e01bc034806d008e05545f18b67172a2cdc5e1801f012609cc07787cb09452956036806916ce2e5459b8bc300fe007c049827314a92bf65e1827316cd2be601d812495ef001c57ac03321752bce0078033000d2af67be8f41120d29a60c981911e3a3e6252dc6110d55051e2ec82cd028d295607787ca9073181441c4a318d5e077a517c195032e01bc00d49438bb600c47bc450f8a8e064429a819701b2034c01f844682cb00f485d40ef8a1e1ab40fa80ef02ca003249dc00f021117262e486249267019c084493197c6314c6818bc2925b157c1b68746924b059c3868b9c8d2b064c09681048c9b06540c8901a815b17ec05645ab9ca6125631e82a6828b05140b0439b84ea0e6c681440b81ee1aaa163c155024624320aac00702aa2cb408c810f15fa01745ad4155823e047408b8af300ba2c6a09dc15502760fcc1fe8c3082ab302c60b83f7182504ee61a83f118c9001e003813b02aa2cdc2a3853508922f8c1a981950692065c10a821104c6102c00d800517f2) (ReplayFast.packedGroup 6 0x10b44984aef9daa019c4584a0f8b7240b242fc03b10bd260e5078167130529a607d801a94b73c9c739818494ab0acc260450580c21412464c71d11911cc62b883790e621ca40d582d90d0a052400d4a2f83561bbc01d80d692f71bbc0d5803b1ea5250e1598358927316f42dc872692633c9c72e8065020524be00c818492530efc2234925813e08fa476c2d306b123962ca877682a7054c0d748c98e321712334c56d0cd1231605490569183205c84448a186f21cc2445c53f088d2216329906690f30de40d541ef86ee07bc42bc23504c91a7634e86a10b89211e0168e6c8b9317ec2e44843832242ba420c565206d1a16008868490530e4481d43b98af20ee2402c5cb100901f62ec807c8fdb0a543f647fb81ee42323f3c58521311f8e0e990aa8947008425142e986ee0ba2185c13906151f3e02990308c9b1624326459b871a166a3e5c03117551ef602d8f0e8f6f155c824479186fa3cb2398c56d1f25016602c8fd88e5306443db42d9832639d209dc5e90275043616c810c8e170dd483447058ae6422a36cc419114101be0378840808b01143fd46c99dd6098413146958dde42b406b466983561bbc04c8eca8c9b0e4c3b1431983fe0c622cdc5831eed141602e828a88ab080c3508e9488831e6c1e0441b8f62068a207c7a11d7510262c787a50b510ee627d8e708733165424043158852155429542c7869a0d140f1826483b70a1c14480991fdd05562b886ee828b19e427341418d461dc209dc03d04be07c2093c43b08821522086c1351cdd03be0268878810b017c77d407f8c86184c353407d859a0782013cfe907d1007603281088017002c583801d01022bda00ecaf32176021400e800702aa01841a9805d050a01fc486401d95e60074627831504c2009c85d806300c2001403e813b0c12049a03ec1970322034c1208fab086200ac607402795e6009c047402b8bb601f2013caf31f56313c0cb819101a619a4015806300c201740778126803b043400e806315ed00760058b07003a05046278027000e09844f98c2d07e6303a013cc2d00ba2d9c0a0801d17c601841a9805d050a017c0238af3189e06440cb8193004e0514040815504c2034c06a831503b5009e62783f3181e2f0c5ca85e71eb609843ed849f166e201c0138b82828b02044948938803b00746254141803a043420b8af318960b1c0a08144862b06440cb8314828b313c0c88197028a0c5612f80d2858f05141f78191032e050406980d503b7090421880050b9e303c03ec03100f9051604280068283020c85d407f95fa2f8a00ec00b003a106c583401d989e177400e903d003a313c2ee8f3b00fe0434040812798a60d4c1438140821b002c58340938062176c0ef407f801601fa00ec00b003a01fe0038af5160d0076627800b001e00740158081160d00ae0c8819701a619d406a401d989e1b240058353160e017403082851f020504629400b989e0d4c0ca819700e600ac00e800b07de01fc086860f028a314c04982610036019c1448127028105161f7870a821b313c015800b07de166c005807f0e52313c005807f18a60d4c14383ef005601cc0498261040a001c0aa80470282049c0328931101a3f44086801f00422c720a0c193020a2d9c22b8c2c80ff2f8c00e802b189e0d4c517807f000e01a41428141218a0d4c1428073058d01fe5f1807f021604545b380691d3d01fe00e8195032e01fc034801a80ff313c00e8a2f00560d4c142814100160fbc627826100fe0094607407f803a28bc5f18bc3092e314a005c00b00fe30b2077c3531e7d01fe00e8195032e006c03f802b189e39dc00e8a2f17c60d4c0238069050a03bc0a0c60d073103be2828c0f126200947c2407f80162f8c00e800702aa011c6168a2f14a9002e005801f166e002c0118005189e007400580250322065c12f86948017002c5f1801d01de01fc0ca81971fdd03be027835303260a1c07781050216103a077cb6708aa2f0a005c0ef17c6313c01585dd0c861b240a0867b0cfa090412f800b189e111430486c90c86013c355826d028a0a0c2828943181d05166278431009e2f0c18a8f0f1cfe2eaa005c07300150506627802b0bba190c30485c50c121b2436c40ef989e00ac2ee80ef0c861b2430485c5028a001c627802b01de050403280670bba182432186c9009e055403c87cf1ede1f2c7a686ad17c60d4c1a4867d0482098c35586a704da0a8c7878b8f1fb22f5c3b48bdb043a0e7c5dc41418c12190c36483531e7e182436486431e7a001a077c64d00ff0504629407d87723aac0ef401d97c6003c003803d007600fc00e802b00fa076c03f84090e0a085c398804f0f7a1f8c3f3879101dd1f9e60e845716c11f8e007800700762e2422b8b508f7b300422b8b5c8f23062c7e988008e63302c5bf8ba116ca2fd42ed81151e311c16007800700e600fc03e84090e0a107c4f94705805601f40ed8409001e001c0cb81931d3e042406080c30e0a18e44f947058c1e313c2ee867f0d02170c31d81ff042e0d241d487050322064c398907b10861a4c3a5c19103261cce0e881cb12a51cc60ca81930e461ebc285817f0e620e745fc4731832627344bc89ef124a2792382c1910a7a14d40c985a9118a210c349c979038a257203fc02b03b6183c0078007189e177432186c900fe3e220edc69300fa)) (q (ReplayFast.packedGroup 6 0x3cf2435c73b0e7221ac2e285f30c2622bc7858c1e90d717a42f6886f0bf62f3c5ea86bf10d521be0738aa918f90b1679e8f3f1e923d0c1368bfb173a30bc3de880d0eb63be42598c1100b61cdc2e6886f058a1acc42e8c5e9e9317e42fd8bc09e871cdc7a0c5af0d66041a5cecbc1173a2ef279fc73b0e7217bc2e285f30c222f1479f8bfb18be3f746174f3f955231247f58c589e7b3c2c62a4f3b8b9a172c6114f338c0e1f3c35780929e5b092c0ef463d8c7a0aaa78fc78520952e762e683f303492be61b981a6906f00d457c4835869a2e723f2c58f1e4d16d601285f91faa21ba194c2f9065220d42da86ad0fc916d641b88351f4e1ab42da4f1d85e613d278cc0c708953c3e02e808e8edb007c3b64f09809a01e277cc6071f2116d637985b512cd3bde0188eaa9de70b246fa4ef186e6311a4fec9fd133a02ac4b44eed8ad2129a768c0051c760b246f04159802e0562763c0c904b53aae75583bc9d3f14dc2d34e7b86ea1e842734e7786460e9273ac60d07c92e9e3338ba690ff1edc376887e836b0e4c0da4b9f86662e7a594c78516511a160c8868496370e4458d407d805a01f2239c2b908e539c61a9800b0c9e0d241344e6f8046001241dc77b107539b62b2906a915301944544e6b871a3e32540c38d150105c60ca81709c17137c7054a89870e0e141c18a889cab0dac3a24845845e2112727c015001e036a6bdc5e11af5392e6d58ca707ea36b2691ccc30226348a705c06d07d537ee30d85c4998f00fc1e84cb790960e9263fcc7f1a3132c66b58cb1196e331a6f4c53f0a6212aa133c37b04cd37962b98266921334dc0cd8cf282a70de40a944998b322422159c2b30931361e2008dec9afb064c7c74afd95fa06aa6a1c2751a8535ee01f83d29aeb1c8c27b4d6b9ad637ec1fa8e0a996f0fcc65b4d6b87f610046f44d679ada112a01ec03d1ea5359630d8662990f321c6dc4d618496092467a46958ae63a9404c86949a87180481a4d2d8bc20f4a183c38d060d336e3868ac0860f409c1834c93941613ec50a49099e3a324c2cc8f1d1211324e0e289069923030c00d47d18b721f4237bc1830279126637b84e8892312642484c8d91ca06f47934b1396263762476c08d02551cce6fe8e1507f632e2349c7330d250b6e16d88ec8fc716643f18f1b1225322650984fb14112afe55f8ac0990f337c2198daa9907018c0954c7f822a32e263bc5c10b721bfa0aac0c702a92b562a8854f0a9a2b5255fc4fb157d31c62cc8f5f1212072c4894c69942613fc4f94c65852a0a6c4c6492f802a24ba3a4c65906d61d2262ec56d0f211d36382874d20b5315e4148e891109314e744874693ab0d6418482849307260c4ea4c4b8bda1c02623c56d0ddd31061998335057530e60328180986b17a40f8417f808a07c42f4844681ff03fc0bf416187020582618cd3d1c7636747998e28985b3d0c649811d194d2d4e0088b5282030044007810081ff006400b80fe980f16140728c068ab30d942ac8f708f8f1f1c2cd4c298b0a1a347dc451b8a363d42612c16711f92bce2c98af2984301ac7684c1d84f2361a168c35d05a1305e020826298270d843a34c0f8c2e3d5a578c53915e12f2e2dc8bca981708bc1b1865a980f1a5c80044db8b82136a600d079215a05725fcc381075d0b0672c888484a7205432d82c104a52fd674d8643178505161bf814497b70dfc1ac4b3f8c6a2cfa5ebc2630c8617a433d481b8ea21c42291c27b10f6206c291865a8dbf15a42a4843d095d130636f8700859f0ab4167447388e613023b3c38d0ece0c1a0b8c73905720d620b6c171001205b25e8c36711092f2e2dd86b0978f0794067825a978716e43544bbf8c721b5a5dcc6dd0e452ece19983aa975f18342e243199a8a0d3418c4bad8c0a07e25d5c46d08d60aea04fc281013d2e8e19983b0973f07fc72a48fd871a1c3447e859a89c717942714b9d86260a1257bcaf711e12e6615a8358972b16e43804b93871a4042325c13905750eb61bd864b07592e3e1c39010971318543534159801e05625c3c03504452e0e144828700ce3e923a1c7251bc9091e123874296f7170c2df872696ef179433e4b7580d60a2a5b8cda91ac2094466d425794c6095a5b6c5e90cf92dae2df867c928705e40b9801a85db1ce44a1403d807600f41764b53801e040a325cb530e09027e04f864a82c315cc82d81610c86068a5b3c4710a912d963e084ca96c315bc338826682ff01940bf4b5d8712141a5adc3910d1e09ea5abc569088d2d5630c8722967b182459e4b5385c641e25a8c5851f412cbe02e8061050905861cc81a30c2205821eac3d51c9600fc13141ed86ee07b45974b4d87e632d25a5cf2700ca39725a3c377029e032c0d34b4391d2395c2cd45978b2e06e259fc62f0b892cf630587769677017c0c24b378e72171259ac03505d92cc62c1882883df19bc0f74b2f8196098a0a9c56d02a52bbe2ca8aee965b1c7c3bb4b298f062b9a592c64f04a92c8633a825a89cf19c42734b1d8d0e1c244724b1b8b0a3eba227c52f0a7e113a58bc6a303452c4e2198dce962314b481947bf8e7608e41ac42b1832a0ac43df4a6981fa29a2462d0591e6a2312583ce5d013224c2581c5750a912bf60a4814f00352bde0538af58eae415a494c569125123162ad865911892bce0bd8f2695e3) (q (ReplayFast.packedGroup 6 0x20140f182e10276312c5a442e18e721cd46258c7c83c717bc39d873505c2078c63e8b49088a1a0a0c4c2cb013617ec02681fb0fb63cfc30883ab01de09b462f8fe505e61cdc45a88b91e9a3dbc77c84b30e1a041c0c481e3066a29fc1478ac88313026c0228241172e2da4000853b03120f8c0858b0718590f8e35982ab072a0cda1f0c7371fa222f47a043ab9e7e184c617439f85c2312a1cdc6bf0b910b1601282c486371adc1cd42cb8136087462642c5823e3c2204dc09b000208a204dc2c501360004279862f0c1618c430489f306a20c6c2f186bb07c235b4165874f18850b2e1a8831b06960fe41ef83ab18c60f8c102849d05d60e7c2d98bb716f20b2c5ea439f97e22e2c64582cb873e0b2c55143e398da16cc5e443e186a20c6c1a583e107c60f7c1d585b30bfe31123f9c5890fe50b16404809b00022c2c2f184eb15f62bfc1aa83510c16182418d8b15050e0b1458746bb8e761ce45d7409b90d62fcc79f873710122ffc317860b0c122f746028c0307be302435d809a90d700041148001160221ac5fb83f517760d5439b85e317ba13ac31786310c120a1c601827511532a5c3468a9490d71cec39c880917fe178c5d748098002187c114480388023f9a3a7c355050e2f845e082c5187516ce17d85b28bff30ac1fa8b188b671cd439b8ab115721dfc55d44f38bc613ae39d8b3687c72c5462183f5184d0f8657d8bc107ea2ef21efc34b0e6a1cdc1d487a8854b31241fe8c10800300045ce821b04222e5c5f28bc511b62fea0dec6931435000600083ef054a06f4195c4df0fed06f600083ef054a06f402f8b9d0436084419583e10d660f8c5e485fb09060f7a1f1c35106360d2c1fe8c27177a2fcc5ef82fb1ee10f861f783e307fa120c1f043e386a20c6c1f78bc917ce2ff463682fb156e1ae42798c6a87c30d5414383510636309c5de8bf317be307c17d86b904ea2a121efcbc917ce2ff46368c6b182a0bec13a85cd1fc607da195c211054a3cfc309800107de086c0de8355050e0d4418d8c5f17ca2f145fd8c55058b0bec43742a5973a000410d8211058a0fbc15283571ada138424f832a854b0d44152831b010a0b141958357985e0fcc608432b9e920fbc6b68feb08ee317c07f8bfb16de2f145c28c5905f61b6c0fd82cb0b650a9615282c5985e0fdc62442a59e920fbc01b87371e8a042c1528bf717c22f047a9861118761ae413a872505e607dc2ff8808854b0fbc39c873707e61c8401b8f4502160d2c1a885b90c22144c5f28b6f178a315460886b91fd6127c1cd82eb048207c207fc5cb18b1000610d8211043e0d447ab86ad00022ffc5e68be901fe2e6c1528c37058a09bc2088c79063622bc70542a58002087c7ab86ad04362ffc1088bcd17d203fc5cd8f4d0e6e016c30387bd09ea3be468187cf04da0bcc15284b3201e31ca162c21f0422086c0008be910d63d5c3568bff179a03fc5cd873b06aa15141ab853b0a6624fc1438c730c0209d40fb82c505f6303c63c42c598e630646338be90a6615042f485ed18de31d4253847f0d6e1b4454c40ff8e761cdc02b896705f2340c2f981f5150631ca000cf570d5a086c39d873717ca000407f85fb172e015c4b38fe503f2340c6018c0504da3d0a082cf270209000600085fb01fd00067ab8be50d5a1ce439b800101fe1f6c0fd82f3054a0b1430b84eb0e550b167a686ad1a0607ec17981f904da1cdc392873b0e6e12cc1f083de854b3d5c3568d031e9a086c39b82a5180a2d7c601893f17ee3be4259870d115202344fb42a59eae1ab4681821b069620445b98c85127e0ea4621839d1e9a3be425988a9011a277a07fc211178900061f18ec307c60004108821b1eae2f9416288b71d661ab439d873701fe016c152832b04ea0f7e7a18c3a865732041a583a9073a269a152c3550e721cdc136828703ee18441798f3f0e56303427085cd077630cc23b832b1ffa2e044018c3e81ff084410d8c8107c600045f282c511723dbc45b8eb30e760d5439b8bc100aa2d6407f826d050e184479f8bbd161a10c41ce819f05520a9408e82411f9a2caa07fc0ff178232041a583a913e601545ac808d020a0e740be853b160e2cac08e83df128103fe5e0805516b232041a5853b07520e744ef808d01fe244c08e8b0716550f8e108821b17ca0f8c640834b07521d3a640cbf700b62eea5b7cbc500b630ba1f1c21104360f8c5b78bc4927f086c49f821f0e761ce41a5853b0a661cdc30986a70b8a17a436b83a917b316947644b6f97f60bec62f43e384223d5c5f286ad0e760d5439b83e3050a2f6464087db04ea2ad45b74c818e761cdc5ac8277156a2f4a1f1c2111eae1ab41f18bd983ee2f121f1c21117ca1cec39b826d07c62f6413a8c85156b184c35843e384222f14108821b1eae2f9413a826d06a20c6c02f875f156a023439d87390e6e040c49784b307c61c4c2e286b10db617b46404ab58422086c1a8831b156924fe208893e9eaf3d5c5f24f7187520e744e64f57843e084410d88b5058a31327a9c7390e6e1c827a1c6110d613cfe39d87390bde17125cec21f18992a0e13686b0915f2f3417d83550c260a1c639886f84ea2692435cbcd17fe1cec1aa85450e720d5c29d853306a217bc2068c0f0b8a31e418d861305f60a1c639827515050b1639d8739058a21ac2f785c50c26) (ReplayFast.packedGroup 6 0x1afc2e98031049623e2070c2e5159d008610b802080ff093c593402198c61cec1aa8737004201fc3068edd0d9a0a14354407f81c200041aa834b0a7614cc39a8737159a0a1c1328be518aa00040028bc518a2092c13a86b700fe2972070c35501360a1c5f2835109260c7c5e2815f01c2317a0afc493172d038662a830310dd01fe31a86ba8043057c39d8739167e0884617820701c201fc102802081c30d54143873701c231520afcc630e761cdc0af8c63155230bc11087370e6a14cc29d8355159a0b2c143854109da2bfc07083d911510b2e0008355069609942a0853b09da2fb45878c6b05962bec1fc8a6e915322a454d868d153d22a634b869115c1038607088a895ff1cec39c8b3e95f700045da824b18f52b3636785a50f4d057e366815e955330bc305873b0e7227cc1108aa900fd2aee000800485cb00c47598ee705ca1bb40f04ab584ea04742d54ab1880227ca554c5e10b892a8e01a8f4485cf0d341a382e68b5709242d54a9d8d02179c2244a998e6a1cdc3d44a97816e3242430c0bf10c1279e55f89e6952b17a4471416582ca001a542c0131f65131e4b881c512a9047e2c1872f08ce15342ce88a31cae22043b18761098e0cfc08f4a8381f23b124f8c59310d5259e299853b0b51250614c83911fd924fe6868c1d1b95249e062826292331e5c1e049158efa416246dc7a71d79234e12882491b7122f63d383ae91730004002824b17c920261aa8808916b032422448af8b9a00c44f8486b81f23972431c36b1063314c3b2430d868e0c34142481b8e0a128483c480980020992401cf61042a3a123f1c339110911ee23d865e8f9b00041aa834b04c91dbe3cb8eba8edb03e445843fb87f632ba3adc67120b51d3e2b484ae8e571654793839906220ec2391c4291e6119ce1bf867305ed1c8635182888dc315c483a42e986c239e2163c2c705d11b0e2be8f1e8d6b3c4c2ce43158f660c52087c10f0226325231ecc970232332a277c58b09dd18c66d88d6304a233722eac5d51e59189e12580928c4b092c79945ff8c02259a2f7c371128d176640d880a8b9335ac1fc840307fe37aa2dbc5910a9116d61f883f7196516ce2008b4c8b5f0fc465a45a7919e1b12279c487077912de0e289688917190c323828883ef0bec13a81f6890b173c31244538b1e169a211cc7f1a16044c65443e386d619542a8874687c31764124849500510eee2ec82c9073a18f40ee43ab875606cc68d8d1907ee344a1d5cd551aa20fdc6a9439b8ac2169218dc3b107520dd43d343178c862f0c33d42e580620eea170c40d11250b2e61d8c85096e31aa162c53b0a662f6213fc42313e50936026831a8413184c2e242078e76182439b86a683fb1cec1aa87370d4e041c30a828482d71854358411f88a61a9207fc1c9123d039e39c87370c320c3c39140e18d221a5c566407f96120fd4608402196122e145e28c5517ca008408f849680f73c6c3f1891880f32c241fd8c2e80b30d5c626404f8db60c0c2db80e103f9007e13b8a5c800301e400f83ef1fea0004617401f800201e410980ff003e30dc0278d7f0002007c03c8be1042630dc39d87370d661ae45c48c3a809f007c0008be1023e03fa00fc0ff003e047c5f2401f80f2007c2f4861b01fe084c0278be917d635fc39d87370d661ad43538bec809f01e410980ff003e17a46268c510d7e35fa00fc73b0e7237ea000c001161201e41098c4d00f21cec39c83fb003e17bc7c4804f1e7a2f92027c079003e3cfc30c8209040e0fec2fc88b51e9a05ac25988bd1fa2013c03d802100b206140998b8480b32e5c02c8c5e803f0b2c03c820f003e01fc5f783fb009e16d435986c307be323a03fc04f0e721cd42f688030f9a3acc37f8477049901de2aa8467091610a42c08926803f0b2c6118bdf07f617e40278077003e05aa03bc8630eb61dbc45e807b1ae6039c0108b3318362df4172813a803f12cc1658c230bda01e45ef83fb0bf2013c1628b9105c2309c13f8c15003e2ccc03b88bd1fa201ec0108b7d05ca20c203bc73b0e6a039c2d78c1b0d6601fa00fc3fb0e72007c08d8d7300ee3f4460d88bd1e16238c60f42e18e721cdc30c83170e550b1625987390e6e01641628c2685970fec2fc82cb17be245455442cb87f6013c17086e0858b1864390409b8e721cdc04d407980f22f1212fc13b0259078e39d87370d6106963868a9c80f301e407fc0011611026e30b84dd0e4101fe12f8b6c80f3026c16580790d5a22d403f83fb03c60b2c07f81a4849b1734200824c80ff01e435688b5059617ec04d81e300fe3cfc07f8be5185e184c1628c5480ff026c0f180790d5a22d41658f3b00fe1004608407f8bf61894359804d0e6e2f9461784850736315403f8c50858b1ae43114079809a0b2c03c83ef07f60b121cfc04d058b2f943ed8d03031331546178edd16d101e604d87390e6a0e7c165818907560f8445e8fd1058a01341658189075622f47e8876d116a3d3468187db0bf607ec17980ef04da307c5b18b3301320f8c7f28b9100ca13cc6068ef911a612cc0858efb00f200845be44f38e761cdc55a43e3983e1cec39b8f43184d0f8679d8ece875717ec0268bdf0b9a189c170c8bd1fa2200a0f1c7390e6a0e7a0c4cbe5009a340c62a82cb1e7e03bc136804d01361ce439a861107c21db462f81890736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc6d0486f8e6a2f6a428c37d124d20961568c249013048413142d186460ab416848058afa25023e5c58d07811eee2478f828f1f1e641cc473b845e1a4447587b48e37158c7bf47138b1a421a35dc50b0b590e6e1cd85611ee909de13c82771b091aa63bd88288cfb15443be8e548c8b1a5c07690648c7b1a1c49f827704ea341a119c2331ee517ee6b48da90492339a2fcc5631ff1043e087863c8b0f063c2c384290dcd0c9633083c10a5a14e475a8347064917d64648770862f1c6c18b42b7846a0a240c8837d06b20ad415b834b0bd702e4065801a8b931a8c3bb45b58c1a1f4a2d7c38d12ed10762e48cb10b5e16d465641f78b8a07dc304841c8bcb29a414440d5802a003c06a45258ac20efc75c850d0a7e12a2244c4370a4a12222d5c58f01c1150611e8ba6897703e40dc4485851e3d42152c2a5090110ce1da8df0880303c472f439f86e6159c64e839f03550f7e72e8b4b0cd10f4638d87170b890eee59d80131e890e7e3f282c510a50d2e11a834a86af08d4762834b850a3a0454a8262865b16343ce8480862f164425d425d8b1e214c72f8f2683f716342b28481054a0f02011c023009a28c40fd425984b209741ac404980923a82172cba90db61fe43af87128597163408342c5813200ec72f42ab8aca163c1c081ab193a42b44298f270132397a152c6111e4a3ad2104c06907cd07de321820883c7112c022800482d70e4c3bd901082371cdc73941058786033422440e18ac616a2056c5fd03ed01fe322809d085d01e63cf881b2025016624f8f00803f02b44f9811b18c6007c03f80e100f2187c7fa80591fd62f941ef86b302d604140858121167200045fd800518b209241dd4105807214ec7a2810482d700e4030816b0da20984094808e82d71cec39b816a80f301fc7fa80788237046c03f861f003e0004115411b98c6007c070807f13e6187c7fa805907be1cec39c811b05061b442f382030b89046e7fa861f00b23fac5f283df0d6600041aa828916d21b2c08b8bfb000a316408d83ba835f119c0cfc55710fd062601c83ce82bf23a4073ce57163503864f9807f015a31241fb8ff5185d02b600f8001065a01fa04dc09b015a29843298a64815b196432a8aa481372a9c5338657155901fe6268c63003e0d2c1d48aff153100ae2ee86cf0cf900860478035035d007e5f2802118c61cec39a802b0136038400f85e704c219f435986cb042a2ce4000807f000a313455a8bc480ff00046398bb517a6173c056401f93e600ac070809b06aa14ec00f806100be01745e281bf050a02045b48273023624ac0718a40803f00846268c63004200ac04d80e1157608540c48039011e2f1400f83550b9e01fc1428b6904e6046c52f407f82163fac01c873b0a8a14cc39b8121089a01fc1e883cf0b72127c07387fd1ede078c136819f054d039e01481dd16920b3458f401f86aa1b441438c4d003e057c09080e683132aec0c4811b0072023c08582150a8a1ce429d85330e6a1cdc2a085a5058a0e5419987a70d661b4447b84ed0556209477382cb1df6060c1528e5d02421132165c5330a76169408d8039013615141a58f270596113437783d1098e171c4c1802916450b2e29d8f270a66169401c809b0e760d5439b8121050a0eac35885b907a2031c2638a42854b14cc2a085ea8313313410a8abb013606245e782078496267a0c4c2150072026c1aa8189050a120c00fc6d102be046c62a801f16d106261aa8edd0da20a1c4de80e702bf1afc62840e780fe297413a8c5481c300ac0108c6300020384073815f000a313403c8189116e3b9c3dd8023161106266288c2f0d7e17e4242415f81ce026c39d87350bce098433e86830d96313455d86b300021ce439b807914e6198c11385f30406121452c88b70d2e3b9c7298b4481cf000408d8261000a092459c40e198c6008401580e101ce046e45c8c5081cf03841eb8001189a00146288b090b9e008c35f80e70f7503be095893480ff0004077807f176103be12582491681039e3fc8ee70d5a22dc1cf80e70bee188a070c09b00021cec39c87350bce098433e86830d661b2c6b28c4d000a2c2459c8c55178a046c13a85aa813700041aa834b04c60984404402b804231340af8c6300021cec39a80051822176c0158c550bea1ae4077809b0f1e22bc45b84310d0617940708c5881370004002802b18aa1ae42fa8c110bb600c41a88357054a100404d8b0900c6062472981e116720af4019808f0216048410a8b69178a224c46f84df072a335a0c4c001000a176c85e40ef8d7200040028c1100620d541a5824104c61eec3fe8ee71ede22dc3c7835708022c240198063042a023c5e2810b04ea0a9a015cc110002001439d87350e6e1b2c0c48b09080200ac120868117ea2ddc218826d18b21f2c4288eb30d5a22dc0778206805710043658001000a00c439d87350e6e00ac3dd84310ff23b9c18b867b0d5a22dc13685e501de3164103c80501cd06260c4800106aa15141a585330e6a112449b4189831207f401989bc831301740fe415f982231440c4815f0bee17ec073cc5f01ce2f120c4c0211899057e2e985330a8a111c00083550696099435f815f07e6100400288b9161200c43dd87f90ffa1ab4461818908662ce47e68b690f9e08545e2418991723fdc10a81890f9e2f120afc001000a) (ReplayFast.packedGroup 6 0x83c1008eef10ae17ac0b8904c9153289c3c08a1e8c7b1a6c4544481944a1df451343c38ad20f2425443c18c7a24fa15dc48105760f02045c08b07861082523c0e501c6291a5f9ca1f0f0e28925f8c5910ed213da15bcf6104160ada5f7c23506e23b147b086cb041e09925f6c20b1ec10b6e16d82628b6f1cdc2db427d8a5a405211cc27d04712cb62c88b2c97d704546904be988de049a5f3c5bd1d1d113e2278eec918f16f42dc8d7480c711a433f8063011d19fe01c8035095108e611c86aa80c7017c031900682ef05dc33f467b977a2892245c5b9118d08de5f3823684d308d41b88ea904d2122c33d4be797ce388435c8e2a97cf1adc35f8e229257065477046b18aa2153c50045e98daa24ac358426984d217a413143fd88060ff46574be197c21e343c58ae897c32b143c38ac697bf2b243c08ac497bb1644842488b8a5e222a276c46909da01b47f94bdb82f640725ecc23510dd2f4e270901c96cf06545b34239847209a238bc7371e6d0aee38b873717a60aec3df83d097ab15ec800404184d2096c0208f9a97a716e42de85bb05763ce25e7c37d035529be30285db004519be6bb8926852b0a5415089b08c931924050842e8ccb29bc4ec45b38cca19bc1e888a90d9623921fdd0930b660fec6f34a81870e0e445404bcd93ba0c8c4e54bc9803211c474b4bc58b263974793817514d1032e48e80cb178716647af44358852420c21a4bc1929e1e1c4a64103871e03b45c440cb8b262ed41be8103046a397479380fb02f6032c60b81a69777089c131825b0bba3ca25dbcbb714461e1c5144bb78efa1e045104103976a2edc2c98f2702ea3a0c0818bbb1d7d2ef63768a0882072d2c1be8103160e00440ab8af89777164c79381751696064c5a38f9b160e3ab457c853305a92ede372891c976b3ed448e45c3821a3bfc49385bd0b852ec600b800f02b92ebe00c81351af12b7e6448ade8da71a74369441f877e143420f4b7996f20a1257bc69103412b0e19b8da4955f1a448004a9f90ba0a1a531cac319b62aba320c5bd0c8121a61b6855f0ca62bdc4424437876a10da0f6c38703d91fbe1e1844a8fc7298c3f7416d9e2205b2294c79b21090d0e2948342819b03345c747398aae304a363c7391e0902e62b380b8801b00343fc433d81ca1a4419e45198ef61462160c68d0b0a10a48008aa510ea0ce4160433d8ca60a6441686c7067a0ce473045e58ca6156c3bd905710d21d5c72b88f10fc64042158c5dd0c75094e72c872d18263d3c28e825283db0e1454f40fd846a0df40c981ef05da07b434e82890bca03f407d82b10a6622da5d3cc071cca2c6a4c1c36b13052e7607e866897373abc394876b0176250c5954b999cb2402a5cbc3bf0a2a37a25c8c5150ba119f6744867c971f299c04c885297173cd48534b898d2e3f121bfc3331d7d07ee1bf81fa970b158c2044b7982722de25c0c79702c12df60b18b2a96f301ac0c24b778d3a2e0a5b9c7a51d792dbe30b8b6e8c6718cc36b4b6f87da3b0c5b6c069111d2da638c8776864b1a6c1924b3d8b262cf47414b63928606e25afc59316b705ec0df4b598176033400d4b4d9d5e0b1444d4b4986fa400a5a2c5931683075472e43178d3e0c5a59fc5931d063a9483c8b3d858a3c9a59cc57b0fad2cde3cd8ebc8a374164147851a913311c40ba81491131118e7328462966706e40eac0f503a92cae53481b8964f2c8c2b681b91cba05cc29c886111762c62591c0f521292c86042812a963f2bec45842a58b2a0a9258ccecb0c412bee07a8afa962b0dcc1ef4b0fa03a3a9483c82c5116120f63ce856110792c3640d85ac828b1e8c0a24b0b8ace4152584c42b0b892c063ce85ac95ff162c8224afd8dc2031c847463b967a18ea457c8b11dba22ba57dc0f11d961b8249bd09b08c513962c5893681730df427280b90356032c12e4ae18072018c0474acd852e0d843c4869110592aee2b3837d09ca0b140d54ab585060c7a556c39116a12aa63d28902954f163c2b385a8954b1a345a84a9b8ca624b2011c30300452a663c5878515d92a56563877d159129ce1be80c51d0129be4e3832313d520fe034883e9177218445d80a284b3358412c4a678b1e250c793469587021a522b7c64f0ef2416a152c3750ade0a920abc01b02ae057405c8c4694cb0df437745a78b4e23c252fc27300a607d252dc057207d29662b38948923300b448c4a438722398a520c5610a2528c62c78cd0937b0de40aa49838caa154472d4977845e2d6a4a0c5511fae1eda49bc4690a1213c20f3c1e710ad24ae36a86430dad13062858dcc806f08a401b822485af0b5c260467f856a41ca2e1c5c30cfd12562ea824b0929246609881468a57156c214852a8ad715ac48c49278702379248cc5df0bba09aa009c013001e0612469c195207239c23d9c7b3027e06721abc235050a082c39a837f06ae40e40ca8b9886af0dfc39a82351ce23c141ab425991a6337a000c00104b1046e2ca811a820b15c408244f3805e13ca192c793064923e63c18b8e836b16240da407f887e01fa1f1c78707c5094e1b1825291ef2d2c52d483b8b0a20ea46fc3751cd922e62c18e6a916f0de457e48af8b2a323216dc00105b522a62c883d109011e562c88375054b1e5c15289188803407420088b083f71e540fd487f81922c8231ec63d1a56)) (q (ReplayFast.packedGroup 6 0x289c75280a5071e10d45db8a1e886b40144cf416b871e072c21a8c710d2627bc4f489ed0e8227b44f48c5d02d6278a3a0c741132510d61c7859911b62ff21c7c1c9123a07140e580b5071e1de45ee8435081e27aa21ac779086a3af454a4435980a1df44b6438f816a10d41c78794886b10d42078795839627aa21ac1cb13d602d43ca8bfd08f615fc0c7854f144e28944cf8a090e5e245432c87d711d223c43ab84348f2b072c05a89eb038a05c44b5462d8d4218b2364c23d050d16de07980f7003514a61da902284d316645ef8b290f1a2baa0abc19108d215b477885910b6e02cc10080f71e2a0a2a09ac373032208d406285290e2e21441348af9026a079407b815682e33afc75e837314e605c43658e948b230dcc778876b10c114a606282da88f70dcc778876b0ff6218222ac2170da90e3e2c88528857704a4095803301b502d605a89fe83d71a4414986c8816b26cc15d847b016a2ed459b87d101962fcc40740b593660aec23d838f02fa3a0c0f5876f0b223c9c0ba81d516963b5405a83731d7a21843bc8781144a27f450f40b5857611ec1c7817d03d63a0c06f80b517e6115451089db0f2a268222ac917105a11544aa49fd905a267a48bc99d171227f432c8b8a8f2b0e242bd84290d22297205ace830b223c9c0ba81d502fa2d2c76a83710bde02d43c0c08703ca2eea1c7c9b308f60aec1c787950ae62ffa1c7c9870576394415d847b17fe0dfc1c7818f166e28945f98a1f0f021cb44cf8c17045e0dac50c83e28f03153c0628c5d1d7e2be4190813f138e305c5de8e988b67245c0e4897c88f727fc2d989b70b662f6c23d80cb17f605f44d889a5121a26343c0838d0cae0a7c8284bfb9f5a243223dc5b317b626c43c0847b02fa3a0c06f89a5071a30a223dcbdb0b6626c44b981c512ae11ec7529005014a26345dbc657167f1e048208773214d11ee2d9897317b626c43c089b508f626343a0c3e311d2395c820447b8b6626d44b981c512ae2f6c4d88c5d135a05ae329818f0f0215f4397854f085205ac47d87531cb211ea2d9cbdb05762fec3a08b3f1d062edc06f873b144628a42d980cb181d16ce2c98b15141a2cfc514814f13961a442d98bd48e832f6c4548bdb183a288c4c5857f182a2fec3a0900513460a4c117838f08521a44836474197b630745118a290e82229e4d1882d8d2220b23a0cc1d14522f6c511898b182a2fec62e8a0d0ca615fc2a780ed143a21d43e187531cb2229c811874108fe167260ecbdb11523072611c5991f7e246a60ec103130d2fee5138bdb17f622a460e4bfb980a2fec3c08c21896e261260fc1c5130d115654d88e910e6115260ece8301be1cea5edcbdb1365306e4ac81cf121d30664ac81c512e9140628089409827242c0e48970982307144b64c09839e2472601cf5f12392f6e15d840f05762f6c6018c111d06037c2408ebd1811304651389870902040a601cbdb0ef230446018c13101f289448e880f133d305e4ec82ad138d305649081c9131503fe07f89889827164c7938175169639740ea886112ed30463bc8bdb17fe3a0c06f8c08981f268c4078920981b25b40e7891e98131cec4d18a2912de4164603c65901562e2a602c96f038a262a5fbc953131225d447a897e97b70aec48180cb05762fdc3c880c518ba14b457c8bdb1807261c513877902052ffe4c38bfd838a25aa5fbc0cb17ee164c5a58f271d0605d40ea903912ed2fde4c3877917ed2fee4c38bf7838a040c4b74bdb829e3c9c3b0c9771f3d1ad62be86b50ec1110653e878714f507ae2c884410c7a2bbc7938e8302ea07ac0ea45e98bd21b5a3e8c5730f2907ae04381eb0c6a089a2f4c7d10bd125de043812c84ef25dc13b8d0904ea34125c4c99d20b22882570c6530cae2682316c62d0da929561c88972943b40044c1c68d0d2226da4bbcdbb1b2e09cc68f48058ef6315a39dc39117111b263c389828a571cb4295404f80ae013a148c29102161b2231ec79b0c791cc614989768cd71e0440245d797c22872189c313184110362068ae089e7175c27942db9d0a08d4738837105b5190e149873a83ef190c0fb411f89f6047a027c605009d051e016814687a3064439842f78f260c941bd831d214614bc17b866b214a0f4452a431d86f6428c18e447ba04611ec3a0493f9a4a36741398dc08fdb153c2a689f88f630a3c4ce40c192ae26d454d89b0816b030405a8bda8e970dec37d82f68b673b5c3db448586be121215dc9eb0396261c4f581d303962fd45fb859902fa1fb448e814f0576199419b87ab1bc10aee4f581d317ea1fb40be81cb17ee1d2c2cc814f0cca289415d89ff133e146c4d942bba03a05d42c98b4b10c2053c0be837d034e16cc3d882ba8b6716cc02047ed8b32247458787ed127d2fde3c2878b144e261c5878a2497eb27ac5adc1d112d5146e1b0851a905b0dac149882c968b00d40924899a07204a20a7c5931132053c05f80b303aa2d6a0a7c5931132053c5a0423386d206341568232951f1ad458d414f86f2053c0d34a5d845e0a4c43d493f8b261cd482d85731d4a42b403f8e7316891fb62c981910f563b242b983811d4a41e48568b4502921dac7398bc900fe19ba148c291151e0a7c52b429185320a4453546c985421fb414d8a5c8bd73bac36482648047181401144558d222f520b8c455046a) (ReplayFast.packedGroup 6 0xd0413d41b5943607ec03b8bb71eda163c0da85610a061c1c4a489b31426289c4f9858307b210a458d86971f9106d650d81fb00ee2edc7b68a91036a05f40d08a891366289c214869716a106d62ad872d1eda40340da89b3142628244b5858308ce06343458b1a836b156c396900d142628244b58a2708ce06343c79021203a10a42c086f10e1213e40b18b6483431e3c5e9902080ef07ec50d80771eda26cc03b81b51462163c25f8779074616b42d4856103420c3e4448a24834313e43bc83850f1e22c480e81a30e12138406f81630d0e0c3c4cf8a13141225ac0d0858108ce0634410852a897f06d451884bf0d4a267c32c905911d223c472b881716364224055896e8d4b28a44d085850d2e08bc1478acd148514a632c88b720b112fe1c28a310f321e3c4a49021116240740d187090ac213e406f816309c21a1c187899f045e0a3c4759058861f0e144d08a15103e282a0dacf6d136628c452c8aa70ef2289c58d88fb1cb22d1c512407780ee2d5203cc30f12e101de2b38ac100ee156c3bf8b4711d223c43ab80790a0613044f9899f1412196429440799cae1fc43bf855b0e5e267c4c38a130cb2063c2c4864d08521a9425f81b501be41dc094407795822894397879f19a201e480990790e0a162c27c813f0dd2261c5098a09031e01da5a3d059133d2cfe117828f0b122cfa5a1cb4320b123065fb8970916f230447841fb83f627fa373c4290b021b9a0fdc9eb143e2d1c50d8bc103f622dc51384290d1a0e1c5a8cb51159b037c42941fb94362d1c0fd8bc11162407455d8a1883f7287c50d8b4717823db456681fb14492f064f58987038e24745db89ea977725cc0e18956976f40345aacb55130d2b3656689b2971327ac5bdc987038e24725a3c9ff143e2d1c4f54b7992e2254c055905696ab070c4b54b47968e1cf43408ae1133e0a746dc4b4793fe2d1c50f44378aaa10a421b4b47943627ac4cf907f144a41ec51347b1968e1ec44f44b47852e0a4c4c94b2788522c9a59fc69701da290a187c1c312a905063cd86a3061e050218ac18d1ee6119c18a4b29871a20ea593c0ed16a106960d289a490ab256c38689648e17193c38543338666215257cc75914492b0652c8a26955b3af4838872b20c625c42b08bf6952b268c51489cb12de23d450648c991923b7a548cfdb144928be1a3823b145d04060808f0e91c7238c1f24a738e26289a0a4c37910f2052443086ee94cb1e6455348898efe289a40fc28f0b02119c0d084cb1112207a091c14f02451b8e3718b5490df2de44374a618646256a52ec29d0542242a50ec583142528664f5892592d6073448e49219bde38541ff8cba922f0fa41788c8291c7082446dc6131fea0a2a45bc9eb0f06289a42bc29713d5214642889a7052a2432428c2970532244a416cf6b144d1f463e880a9014e25523e8c9070156242a160c95310a6037c16047a186e23e54513474b92e6214c06f858514391d062148aac8beb28944f58789143d08fe11f8398834f069c217431d8f260c9418e85b90be91b7638c88c9214a1d2a2fac69f0be9110639a9005088119ce3d08bf8847f1c9c0d1869b162e0e640c987370dba1b8c3398359047e24943e8430f875e0ec41a3830f050d02fe5918b2701e219a458c8ecb068a02fc43089432031131611d82ba82470df4062874102450a4614884c4904f03e43519090901f0a7c53647d1925e223a21ac07b1581100621a8400834f2dec4724123968e1e440d3852d02920754091477d81f221ac59184bb0a5a14e40b988bb116d1d06062837d168e29940d38b230a6605247cd8d7c8d93166446d4695818a1e4457c852d16963bec79344bd81f206a219fc72f08521a34743901108b212f419f865e8d2703e41b88e851d8a3d847468e8b11c6083c42b46618e6a110675290ad088202cc4a184ba824706fc04281228c932c8483c41a99cba06e429681a88baf03e443584bb0a5a06a4590889a823f1c3408f41a996462c9c0b98861104e048c01a81a888833a940599079070215cc0c88b2310c23b2c45b8baf0cc219ba21ac035025909a6176869c839f03e44818bef1d0904d672b8a9116362b2205ac35f06ba298203dc9ff0c9210d42cc8135039e02d42eb877904d2058403d40b58c9202d409a859310d6032c0e787791d761de42208bc101523af434080d919ea195c7914649839e1de405a8bdd144e073c324878513d519260e780b5081e1de45ee8480839f10d406581350c921a540e78693118a1b24587868114420a7c32b8db88d93166403d876f18191a4e21a891c839f04d421a86490b2602d472e80df0d2a05f45e284290d92073c4628741215a28844ed869314511d064b789690d26256a364c91112361a4c49046958196267a349c38d1549192609a8593086a032c32441d383a62472324ce5d133e192434a891d118a2892324c59900f6103c606905911e21d5c32c88c5214e02ac48344798c921b242174435826a164c43580b4871f02340964135930e072c1c7813513d62fcc0b5c76f115104d60e5816b026a055e3b789ea826b1e540e4891d016a05ac1c78bfd026a15fc50f8ae102ae267c21a84290afe063c2a78a2514121cb41f188e911e21a943ab8479204510d63eb8a2482d705ac1c781c9086a032c6098499123630547528657014a2cfa21ac16b17fa))) (q (q (ReplayFast.packedGroup 6 0x95e32c80ab04ae4162123c72d1092212c2838e59048d0da657d8e8286c3112c78183c916110d6e19d8cb8863f0d1418f433b87fa248200ec0651dfa007219cccbb0e660fdc65a4089802224ea041c0890106006a17ac23503263d9407c8bd90eda12ec74683570c9508fe0098cf0830f1e4c0c3837b03460bd434f823e85ef0d8c11782f6864b2d9c54b431d81f22c8c25d8d4502e608ec00d808702550c1654b8304862f2c8c0dc8173152e04a218ac3690cae02ac557881320b90c267518b68860b112c22683cb085a006a053c573017e2c8c0a480a685ef1a5c45c4255845e0a3c417882b102e212c12a856f09090bd63c9831705ed061e1928793063a061c38e86dc84a70d841918253196d0b061c387c684f71ebc05342458d1e0a5c6e542339d620c1205cc0ed155d029e82d8ec10e0901de50d8077017227fc17a839f05822aa406c80a70f4a3d9c0be8309081e09ec39787d112da276c4d08a0b0aba0e341d7836f02b627240a18559046633343f5824515e90c261cf87e515520c243d28f67081e20cc54a43098f4a0c52160c9ff014e0bd4184858306760b043bd8a1e8583029c17a83090b060e7c0be885301be0ce419d81b10582287a1a0cb9911f50cee42980df02fa28844ed8429071a116c55243399236241c488891f0ca60db45944309873e160c48e83090fca289c18ac4bf06590c263bc879d12de288c4348a2885eb030405382f50f4a2c2a17ac0c113fe328c05280a7105a2c2c3bc87a3123a10a45d382f5118a17944c2899d13620e4c07182351f8a1a1c5c142f5944226241c982f4814f029c184856108120c52184c9ff014e0c245b98aa904f71e94419827a862b029c5b980c086270e4c52a4309a0e2289217ac0e31549029e4ff8a1f014e41c417a8309144a1dec06081b1123a0b0643482c0861341c405382f5144a328c05285e485eb20f451341f792a6059c4ad40a7943e41c40fb8a13144a1cb42ad8653123a28244b580a708ce063437341f7994602947b59071144e287c2f28a24836b1c344ec40c19f2e247205cc0771436030405c89ff15521e942c585a90ace3d9c66881f6817302e403b80c114361e940da839f155228c420483af0ac20dbc4ff8a1d0e5e09ec50a89a112da282c18a89c8836b27fc50d807701822aa450d80c100ee1e9405c907105ea15842d485370b5a14344f9875d07620c240da83af11c60d6c509896b144a267c2ae842907b21964055874919d6380421c86e904c221c43d984ae836b17a411081b502550c260608a1b16e601da17ac7a516e607de419833a836b0e5c09640b99436030403b80b9081215841cf87a5075e0dbc0d88a31155227fc3d285ad0a262a545568f21065a24e434d8683177d02e603b80c1036a02e44ff41b58bde289a05cca1b018229cc50d8077018206d40fb80b9131625244a3856106de230205cc1b5144a1e942d680b9144e0bd44a340b98ab6158428690630b5227cc50b89a3136e25bc2bb83d90852196405580ed017210e20fbca1b105a01da0dac759144d030650f83a300ee286c06089ff10a6037c8388f6d0362116c2c28338818327fc1d18a1b036a01dc1a08583201a116c06083710eba140c0fb89f30612193c3298e811312282c05290410ee610da184d00d0d1a28942ad845b0866261a0fbc503046a3a141b8858b0a16130429785330a6a0d641848f611d2a3a2c74683d503ee3a041328121043a1092184c30906261b8c278443390620db44b543418b06116c57086810a0628942ad83410a56159c7c384c11e2e10cc4f9452b8ab614ac44288e911e2395c3ab904116f10d064bf83411331160e2c5854b8aca1e8c2d4452b86da0dac4aa43a3836a01dc1d18a1a89970cb43ce84bf89c216b21d6c2931b8d0e8e3d089ff20e2289c3ce8f6b1f2a3d9c1b7833b84f6289217ac36f04f506d603b8a1b036a0bd419d81b110a63db4481907101be1de450f8a1d13fe0ce634683a3075a0ce47e243ad8eba221440288e910e61d2a19dca1f20e23a1419089ff130e116c806833b142a25941b684be8677116c8068a25097e0cec1b683ad184a0cbc4ad44bf8ca6156c3468830818303044c4895312e60db42c2880481831a341c9876511f6396459380c088b71dec51243ad86ce0db44ac42f5836a01dc50d82f51eda41c44ff8a1f144a26cc3bd89fc87471a343a089b485eb06d403b8a1b13fe0bd48388a1f133e261c4b58a2515c20dac2ae868d0ef620c21cbce4f0132042217ac2f5144a156c50f899f130e2b843bd83418d1a218a17ac7a3161a1e8c1d688de84f7267c4b58a0911ea271a0dac07714361e8403b8a1b036a289c0fdcf6d1e420cb43ce86111d461cac39341b580ee286c4ff81b503f61cb439e855b143e284c513899f130e25ac57080ab0b0e119c41e8a0883f72be48388a28836b328c1b98f6b014a280c51189a30cae0ebc8388779145241642ad872281733ec422d407793d607ec50d807713fe24940da873d16f6299418780b9123a23144cf41b596f6163c6688a2480ef01dc4ff41a1845e0a3c84b4077943607ec03b8bb71eda163c8068fdb036a1de41cb83a3061e16b42d4878f116240740d181a109f2152c2b0870901be058c343827b0e5a284c504896b08ce063417a427b92da26d45058a15031a119c21485810996220c443865f103a) (ReplayFast.packedGroup 6 0x1c9419b85990a2a31a46d38de3036a26bc4f2828f13351bf63c386fc8a9f31741dcc96b0a9e01ec51389b3142615ec1dc89fe8f0f153c03d878703a227844f784352142269c1dcc697151e0ee458d478792c225bc4ab873b8e76037c47646fd8a9e01ec3c381d113de277c85089a70dfa2a3a3c3c54f00f625bc4b2895712be15f427f8a8e8b13154c2c443b991f623fc3e183b88aaf2a045498389156514062dc85bb19f112362ab848c891315ec280435d8af21222182c569060909163c1824485eb103c17a40af8d66214200ac015015d00be1ae802e80e303dc038478580f627ea22cc37308b10cee27c833a8efb1fb403b46b18d6201da373c2bd0dcd1dce0ca8bc8816306545d740af803222ea001c0b1000602ba3acc1c914911d0656e8aed0e822ae23a9c143035d122627f87d683171d4c43e8488805f0e0c73b400d805e00340c5448d8dda1edc7ae848c8e970e4c55247498cb22e2c48a46c3855a0c8c47e46b5815633f22e4cdd904963692228cb8d03362d3a214c03f02590ee62bc845085ef063417b42c186ba0b0212ac22f051e0d741918255090a0b4442586e9102a2c94493437b89f610a42ce88a310e6220422f8b1d07710dde14782c186460b02173c68d0d6906be27d81ae82d313ec4a041579ca2166462d891d02ae261c15e86e702d201ec43584bb01f214b417383790efa2c840d542e79ca22fd2159c1d10e921b0c4b7418780f615ec45188a51cae21cc0c389e513d2278419f89ee830f07444b788f912d105a615e86e71ca216640de89bd0eda27c407c8187062e1c940b4837705660dec28a8c691c3d061e15e86e70b3239440de80f905ce0af437385991ca206f43b689f1137a1ebc1bb818713d607444aa896f12da414c4b443778e4a17243a4837714c51d260e8885512dd1bf627f89e48deb10bc58146119146229472b8e590b361bf22f4c0a30de9055e0d881c50396055c728899312ba27b430888a100f6278455f8b3882af072c0ab85e88e83059c1fb45e98f2a06c415e85990dce2ff42b988a10e820cbc2f4814903061c94644851101ee284c0da8d5d0366349a3a0c1c912391cae327800b024d1c9e24781268e4701945ba472180f6284a38ec9fb142a41644cd4719836a284a382c97f09f626020a7c14f13d515362a8854d14150e2e1c9838b13b91bf64e8899120b2276a37dc97d131241644b840a3847603cc21680b701451bd6041812b025a03dc54b46a79c921a9a100cf63187101c6040820100e1153e2a9854f12c11bc670f8d5b09723822369cedb0fa518ce74486c28c5b14bc8144433886627ba0f4c1e9166918663c28a2686ef12cc39281b50b9109a60c9823503de0ddc1348a828b9316642888c891c8506d60da8a2685cf0b9c2e4437b8c5a198c31986d282d303e41bd81690f551726198831885cf07fc6a28179066205cc11d82e70035150646b86f105150bbe77d850685cf07a45c382e682d303e42ca88270e421a8c2e4888f069a0d1c14581690c323b94177820f05d50dee1bd867116c21bec37a869d0a820a2c368860f21451bc61428e8d1d16184c468434b81f2064c11a837715060324176834a80db01b429a46e7814e3944371c795130d1b760f589708d4b291c448469b8aa2154c4b6440993c210244f7468b930207144b246838cda1b5a330c0a7130d197e11782930fc60f8a325c1291fc204b2308c9bd18e117a64de807a8bcb1e1c3eb41bd937a06f22cbc29d1319139e1bd84e68b133f5c54d458785262bda2c1c0c9116203c44bb8af28adf17045ca45078b2a1cdc2b4850711ed157e43f821b2049157605f8afb029606e42adcb3b0249029e05389c68ab33e7c5d88596846339541188a2c8a7f2d4c7874037844a00dc61a453596de0764472453383d6267a295c95512d207ac4b645078a7e15a45cb84ae89e3246c48f81eb121510264c9839113d21ec420444bf974e27fa25ace4d123a1f9c4cf445980f615c444d8b3d0ddd11462148458814f029c2284459a15212d422c44519ca227aa21cc57b0b3910de2cc88bc8867166c4e64401818e100437040a7814e271a204c57d0d1e195c46543fd819219d46b3887e830f0dec1fe40a7814e26ca091d0390259029e0e980a702462c3c5ad415f81ea075454b87ee8247048c0a7c78b1449048e0a7812316b5053e219807b03a227fc512899f12d62ce44508c88814f074c0af80a7200a2d6a053c0a70f1a1e140c340a7944e0e542cc840903a21ebc3ea896b20fa053c0538a13191214444ec87250e1a390a204c59903a2102403d899f12d6284c1478661114227643928c890a221c346e14409a0fa25aa0afc1d102be074c091896a82bf074c54c81d102be268c514896f029e22844de8a17141a280c27d8b3882bf07442be84090aa2057c4aa814f1142266c4cc84fb151d057e2a8857d086601ec0af88a1163623ec4808e590eea41644fd89f909f616720afc1d112c2057c82c443383a226f44b544098afa25b40a783791142055456a8c93151d0ff637e87d516c21eba0c3ca1f030e289a1fbc70d0b363d541dc4307906e33c215fc58902ce1c3418342578abe1cb41b180ab04ae416447488f30a0e1f1415f43d5855a0e2460584508747031c09442cf8e3a1c643318360848f0ab41b1884b048e20ac16743978d461b521c6c79b0e55)) (q (ReplayFast.packedGroup 6 0x3224081cbbd1fae1d12062c0ab144902e60e2857f096e255c4b6896117a223a443980b8816b00540e280b300822cdc4b540b3816600545fe859901561e9c75e804081671c8402080b1018a05c40ab89c7002a02ac02080b1018a05c40ab807b016611ec05a40c58162005437389ff016603144e58103136503160da8015071602ac373818f00f602d462e8a27144a26cc4cf8c170e5e19341b38844816b06d439285990e0632242888741177a38fa059c0b106fe0102058cbfd002902ae020876f00f6284c5138041002a2ff41bf900502ae0dd41d48321138e20944ec40418f2a005600a80b30156261c03d80b500821db443584bb097a14b434980131136055c7cf4041816a01ec2bd877d0dce198405880c51162407406f80f502c632242ce88a51cb2010412a871c80833afc5a4869502660c4402088e4818b1b9c36480b186e61cd483c9005180224ac05886470cdd02d659b80b5136601ec644877d0af62a3c51340ab816600543be807b015625f44c0870512a615e406289850b1216744c488a3114a1dbc72b8873067e262a062c0ab00f600544c080b30866254c4bf86610ea6103c4c440ab8166005403d8599032602ac06280a701f212ec186807b034e055c4e340c580f61664062830d018a12ec07c82bd00f60dd417a904706ad031603d857b0b320ee43b788b1203a037c07880f502c6031408d8255135e25945088785062a266a08dc19306e21efc18583a8818b15d42ca8737032610bc37a88f702360c2423a40ab816602d433080ab077102ce4c3801500f603143b6886b01f212ec2968163016606a43c8801302ae3e7c83c835f00f627044e189cb07ee26e2059c86b0aee1db43be807b086a02cc2ce88a3114a061c72b87e904d2055c12b81a5063a0aca0d2c9e312ba3dcc4c940c5802a19845fa80c5034909562bd877d0472095413884fb0637281c4d681eb133108e64fc8169140101064308b4906fa08e42458040818b01ec509807b0dce03142bd8b0f0efa32244ff901d02c622c406f827b84e209561bd8a0a818b40745a480c50ec106963738661034a0952129c253145109c64a087d71331095603d8599191214443d587030cf639020d2c6e70b32401413d86e700f61664644851108820cdc3328dd4816711442cc89e709f607444b140158166069400a898704aa01ec2cc830d097603e40c9807b034e09c2186c4bb01f21db43d3831b12060ebc186835684e309c41abc92f057509c63b684bb0b320c6c03d819301f2069c1ba886b0a7613144ea4015834a02cc4c3876d0976058c00a8bf518ba228405f8271138a263c4e489cb20a626ea138c6810b321eb403d835704e209141f1865511d2372472b829d0701091650889e914461b0c55b401590d614e429684bb01f21db40c9807b0b32069c5fa801520f23b2c39187af0e9906964c3866101660694122825583aa1642122c1a513fe01ec1dc876f12d60d940c689b3143e407445880f501be1cdc0c986e7048a0dc41d4830b06b208b40f68a250e5a2f444ec8c1716ba23a2122c57b0a560c544cf41ed86e2411a0d2c07b0b32069439b88b10b2a03c407a8bf50ada2c3c05f8b1911ee391c20d41a597ea317405f825503da16643d68409020e06945018a23136e229c51441a5834a1ec4122851a834b06944d5425598ba102405f807b1d4a41e4052813f07aa26bc4cd825513a50f5605f86e700f616641ea44098812269a28dc2c113ad13fe4c981d112a911464f281d112c910d64b081d113c10f563d783370cca06d43a140b381660f54219c987016b103c3b681cf00f6175c4cf89ff144a289c05a896a87ab02cc1ea876d130d0f564c380b300f603e425d816317ea317445080bf0c920d7c4e489bf1396270c4c78b4313710d7e03d835706be27ec50189e10d8627421c0c43308690d7e03d827120b223c43ab865902520d7605290a686af276c51489ed0d862852138c9a31336264c361899084d312ec0b1886b0aee03e411a826915060a1434381f300d622640b9825700f60d5c0e889ef086a2734386827086af25bc4ad885504e30ab43b3425792b207444dd41a7846a0d5c43740b38cc202cc0d38b370ede17bc055895312fa25c437d8c07131102ae3cd83b1064217bc3b78b370dce01ec1c688b1203a068c1cc8aef047e004c06f80f102c61a1c38480db06be0e0439680ab132e25844e88233831a0f52055c35d031a08cc11780ab04ae33641388ce0846726445ea82ad071208ca1aec35d12a90e064d089db12da063422883d486bf26ac4da898d06bb2f5476b9058834f02cc5fa807b18ba0d7c0d3897912fa25c44c08973131214a41ae80a506ef0e3c4f941a78ada1cdc80e80bf1162165449780f511ee2c6472381a686bf2c3c4c3428f92ae07444d340b381660ee42c8898703ab03d40dc805f025502d605587488167153c37e8661130e01ec2bd86e7017e02cc0f681d5016a280c4d189b713de28a45e6851a816b07b4373828f1356265c4f080b506ee2742147c73b0349094e4d089db13da0d7c1bb41a580f6269c4da898d034a18cc82c41ed80f626bc4f2899b142a1e140f689d3045e1964147825283ab075450189f713460d7451441d58d6218442ce84ff135227d44ca89df139e0dac1bb40b3817e0e0475290ad0ed602cc0ea8787010604aa3c3c6e70cca) (ReplayFast.packedGroup 6 0x2e6a0b4c21b1d8d04961b48124828315c41b98eaf11361ca42ac411f8082289a07fc579027205a206cca5d1236032e14d899c813704e408f4041813601040e881cb027200544c3840112d5029e09c80ab002a0a3c4d786e102fa04fc16889a48137074c020c9eb014e01043b68139002a417c5ff40418082032c053809b06e2064c38b8595203a2d2c1858e84813739440a080b88083050409c815702d601043cb82a5170203644df898f0d6a2562020c16b0b2a04e40ab81410082166460d837308b20f7c07f8c890a221a0404d8e1682d7050409c81570171050605381030326165480e8b4b02820dc40658e8506161c5a0a0c103027222c406f901d02c61dbc2ca8bb506e611641ef80ff142615ec2a68c8904f608e2081c599180503fe4588571169a4072053c76f014d02e63ac893c814f04e405c80ff014e005405585831425029e07f80a70b2a02e402081390196284c2bc8bb51c9a2c543588c89047216744528e59143e2f4451240ff936602e45ff8161008204e407f8e4d0b66308c19e891c817304e405c8595014e050422c8b15142615346448579144a0d9c08141419366010405c88b101be0504299816a8283029c09c8a21134226d46068363045e0a4c0558a1502fa15ec348814113b505ae0208a1e8173010405c816117f616642788fbf03921b744c441618272058205cc0b902d5058682f80148173131c0b08c2103d63d2a020cb37008204e42f7815680831e6c09c8599030e0e640d18b170d3e029c5da80150082240c1c6901d02e208fc05c893900263b9456f851103e2360472082cd1a7d061e3cd8139093201040b8868a82830ab41c4887b0a4e0d0c2914139827222a40a0876f02722fca0b8d06f00f618f431a868282d714ac4ab41619822262209cc141081e050409c8779075e0d1c1d88481072e1a8c10b828682731de40a089030282103c0a0816109020e3409c416182c204e609c8bfe82c312040a081390ef20e6480e80a70e120ec40b18321144a1cb44b5899f136608cc4ec414f87ce1fdc03481b882832fd409cc141029e05ac09c414f828219cc09cc1390ef205040b086e282831de475e8be109022cdc0a741398c3227aa05fc679124502ae05580a7138e02d600a834b02ad02ae0208015027202ac2ca80b51c9a2c7c43586e1027e06bc18d40b581561db409c896b016a1d4c50440b58156407400a817102720d9c2a882bd0af212cc2cc80b5047e15a439b859511ee109c45880df1366141c34886e908be3b5c3a240b582e22d6c09c89eb136607b429940ab8272010400a80ab20be3934370813f035e02d44f489e3132607ac0a089a6816b04e405580150dc204fc0d78e4d20be010425980b50976058c05f8141141a414c4cc41418156005407cc0a302aa031c80b8b18816b02ac00a905f016902fe50380bf048902ae25981390e7a166402087a701560af400a8b5b13d6240c0a080f910d612ec1d78537060e0d1c7b28e8b1d1a1c044768b90828304e40208a1f0a6626ca09cc0410966005409c85950282417c83e8e4d163e21ac4f688b1144226842a68c93136a037c21c8385114620642c341418272050451241718082287a0a0c015054a2fd209cc0410966005409c905f20fa39344f68a211452268447c829d12020b043ba89db017e1534649843882732d6c4b5818d0aa60d944f58a270326010425980150282287c6348a250e6a0dd43469047036a276439288b91c6a08b40838359097604e42f44141808215e400a8a1f05ce2a3c0da89b301f20c5a092c6e1018e157208fd07d0029046e07c83a280830054020811b20be047c7288c18823f0054020811b20be39ec34d84b303aa029c3b681cf10d603e425d8157131e14b429c8129062e004c0c289cb12b227241b5817f014a26e409780050b36047c47d87e91cb206740a38230823700542cc811b037a25d40e589ba8237005405380f9074604a412b80c902ad031606383a300ba04b205ac01502aa0d1c370813f1c9a031c2bc84b3016a06bc062888d0372049404280351285031606f8afb1332278c4d681a1141902d683e8e4d0dc2031c51489a113da26d412981a1017e037c3428b4516c5010625980150b32010482f8e7b016a1e6c51280ab17fe02e63cd83b103aa40741c681a307320bbc34f8f06816b0054020905f016a03145ff8015057a02e4259886b01f212ec2968539062e058c009817f000a289c4cf8c1713b223f42cd82c90cf9031605a80150082417c5ff8015017239ec82f869b018a289c4cf89d912d60bdc4d940c586ce1cb42bc8015062e037c513899f12d626cc34b818d07222c6c1178a4311f6196c3f48e590e8e1d1412782c28173157c74240b58082005473d8a24808300545fa804108021b8a059c9ed03962622020cbf5008216643d580150dc2031c2598a25015605440a58795130e02fc57d855b166502c64b881cb132502ae15e85990e0632242888bbd1c81010600a907d17e9005603d8a13002a271c7288040802b27fc02080b1015600542bf807b018a046c50f865317a223c44cf87570bca32241ae8ef0815702ac00a81c5016601040d8807b02822cdc3cd818303ee356a055c6e7138e27fc00a80ab016a02e402080150afe01ec062811b143e26cc4cf865f0bca02947788c88823703141b380ab0d6200542bf807b18ba)))) (q (q (q (ReplayFast.packedGroup 6 0x395c74341eb865e271a0f2c56500f5076e5e887b715a503f607e8b70835f1cd40d741d58c0232820e9c94d128a1e0c4a841d19c0e389c1f98df6839f373c6e883f51955072e06480768363169c49641af8e6e02c400f417586721ccc20183f91bfd05a6208889282bb14bc4734157a05e17e20a7c50309820f4a06ecfeb01b9048e5aa89ea81eb14c444e40f18a6218a2073c46908e2057205dc379193a039c45882c5203902a60d2886c8107214c07880f520e2026c3f281c51eda1acc05d81750152130428580830ac62c04083812301be1acc34081570d22053c2c2816915b502a642980f101762bcc3f2817501ea02a435980bb10a603c457987e502ea05f407a90711eda06bc1b890390362122c10687808363079412d41af817606bc0e7885301e22bcc07a80df20e2026c0e281b11e1a3b8c0e581570526021c72541cf8a0602ea0d8d0710d661a0405d81af1eda1acc083823682af1acc0d88a7f02ae29d20e5cad1146a2b2c5388585062906be26587e481771acc0fd885301be41c404d81c5017601dc2d58779144e06bc064838e835f0e440e581af1475072e59888ff103a1cc44cf41af95c6190c53c41698cae0eb205dc85301be41c404d81c5017616ac48181af15c62b943bd8168835f16040a7c14f147e2b6c18a8a7e829f0e440a78ad9146e29d43bd8642829f0e44614877b035e0c5451e40bb838a026c838885301be1de40b4814f017505a65718a3b15ca0db42c28391100a20ec552864315ae193c2138a790ac6407a05dc7791eda1acc083885301be41c404d81c50d22160405d8acf15a228d435483910c8623ec6148a711cb22b2c0648371125a04b41d4864f02d107262c78706838b3db44d941bd870e1e0c55241b58b161e9407041b194f606be53f877b14f906a649485390e0d069e7c184eb0a9106962dc8b6a8347293c52886531495068676c86a6833b065407b8007152e01da0b2c00702ca0d4c1a4800b0c9e099428740ed9c9a01da04dc39f00f501ae03580ed0135025625180951f8d063e064844b1ada3b1a0c3c0c90cea112a0c2c4191eb105ae2c281a0802b0054573416198ee399a0abc391185103ee07d8a66828316342d68a410b5101de00a8076827308d45eb8e80826b37f43fb8d52823f142c57f411b8b1e214c421825c82072aec80e40ff8cea2f1a07ec5fb0496093c66940e78ace21e206bc06903b1032e2b188b481770f6470140a787060c8c05340b9965a1c7c55a40ab8156203c56240b5813a035a059c35b0676361c49040b1816202cc3c4877f15d502ce562877b159102c65748aed0f062b1a055c2a10195029e1b383a505d21474123409b802a2932042c13511d101ee00a8a1a80d700545504041802a252a017c79f0eb5005609c804103a2072c042807b023e026c4a9896513e2255c00a80e71091005602081d10136072c4a9808500f625944f88957016a25640be8a6112b604e400a8395090a00bc27f829700d625a204dc07b0272021400a8041039626f404d8661031e25d204dc139010a0054053811b014e01040e580850272005405186e102aa026c4bf90171d95026e09c8085002a026c063848906ed029e04d8139010a005405880a7024a04e404280151c9a047c2be807b008226b450289990b2602aa053c11f010a01041ca81390f6e1bb447488ef1cae1d5458d80a68163021409c80151c9a047c2be804103960e5405889730342037c1d1409b8272021400a8e4d0136047c2be807b00820e540598a15134227c42c989b50157397406f81a080f704e40428041039601ea042c1d3008101ae064867502522f1c0788af2808304e40358015008207540428e831dea03c40ba817b01532a5c4bb4085810a284a020cc1f00810216020806b038a04e403dc0ab130d01ae604804192d602140a089eb027201047268157138e01042b8889b027e04e4726815706e61ca41d4832100d6116450981af023e01ec0b58a0880f704e450489d9182e1dac5be88fc80d716647af80ba8083061c0b08041027201ac03d80a901fa271a03dc161027202e40ab8373032208d416d81ef05da2dda035c16100f6284c1b98139020603fc4ff891d14122c543b58b9d118a14ec0dc899f056e06140358f60830f1cf40c340a982ae263c48789cb137e02a43a4418786e6010421b414193d626cc09c8161028212d408f4141823e26cc05d8139097d02ee0b0891c810b061c04280bb147a061c04280bb0b32103c78d40bb944a19cc3724085944a061c0858bb513d6061c08f8a1f01762f0c22c8a1302820674856907906ea01040d1876b02d629a45958725036a021469141a388b2284c1ba80410b32322428890470e4a06d44cf829f1b85050605d8139033a055c2b9907903220dd439a810b145e0d6482385c2817704e40ce81571d4a042c0d180bb034a24c40a089b30272069c3f3899c834f41e4335864f124e129413e41a5839204e44b987e712e1068e0ce857306ea042c020897b020e26cc7d48a1e833b42b483c8ea503220dd439a8041033a08d474283591256076c7468c40833b010408389b3143e1a3c14c8dba830f25ac0ce818713da067604d891c816b04e405a86e6831f27c44e140bd8f9a02f20c6c0c91d5102f60c9823506e23aa41ac80cf017a0ad45348bed0035061e0b0894e82e339fc1de416b86e6) (ReplayFast.packedGroup 6 0x54408d40fb81f6214a029c05303a90996544855684af334403d41858bc20612041c08300f507160e2807a84ab41c403d425383ca099a123c4610a421172122caab058e29aa11fc7f30ec908ee11a837106b1062e2aa818a82cf026c6518077018e3934416823b0ace059c82a8779047b08fc4cf4167847a20b4509870d01360bcc0c18f6b0e4a261c0b38d58847b3dac5138373047a1de45d989d8847b08f411d8ca300ee031c04d823f8d1a16144c3891d0726038c14f851911961c2c512423d80ee39344cf423b96e6287a11cc7b10b2d053e7dd814e84673dfc03d41cb81b227a20c0c0870102006a06ec05f10a6060205fc077039601ec42080dd017d073e0e789f28213006400b81088397072c09640b3816610944f942319b4a1ae46ed422f8bce3d6a116c3d913e508ae3d280a8802724bc00980d2841f143403d420d8d4218bc85942038c62080c66a824b19d9080e124824f1add07de5f4866283e71c6c03d41ef929e25443bf894483d7214c03d41db8842076a0f1c3b513e50746267851f099906b61678ede8357123c44541a98b1a1e74070419d8a5e3a7a0bfc58b00f505d60ba827e82bb3db403d41398ace213c0d588dd00ba06b2032d01d00ca22c2093c0a10601043642c828681ef236c26c40f3882207da06dc0a90f4a41c41b882351d0a072c131821b041e409409c828680e301c428480a90b3e1de408683ef003e036c742823506e215840c68e510ff607ac469815d01e61b4c1ac9025175617ac2a483fb042e11e2038c10d07de036c742823506e21584054879d20e23db40c680710b1611a482285eb0952129c171856f177213942768ecc80e315840548779021a0fbc00f80db046a0dc43ce87a520e23db40c680f70306394403888d306b22eac0ae9025024e17ac74884a682bb3a1411a83711006086c404412787de40942f5841c821b036c742900d046a0dc4838818d13e61584286870702ba14ec29e8359024e12a4086839a824f0f141e387df05ae12aa07bc6d30a81036e06d850d08f627cc06d850d0a0603dc44980a90f4a049c1a383a901b603dc110859f0a0606343ce872504760d541a9819d02520aec10a828b1d1605fc7bd86ea833b08841a68f6d033a021c2db419d8a06060c3929019093e05fe10181d081ef036c2868503031a3db40c18127047a0d34054812b025a0a0447180f707f6127c01f90190b6d03de3ce87a520e2067206dc127068e08ec11e80a90f3a1e94838818d02fe04ac09680f70cd20a0406d81a913e5036e281909d078e0efc06d41a98a060fbc4718175033b00ac281820c82ff05742b08503031a3db40c180a90f3a1c940938347075208ec1a6867f0ff6023410a82210036238c80c89f304060744252847300ee0f24468861d050208aa093c12700ed04de0438ed2824f39440c680a90f3a140c09b87a50ef241c47b6818302fe1494094801f033a1b4c051812f08da406409382b90bf207cc281872508ee080c11681e282ff028c281818d1eda060c09b80a90f4a41c40ca846d20320d141a882b90752049c0f781a903d6167c471812102fd028e05187fb152e25dc00d422d9a76051c71c42038a061c620f9c56f093a3a441b0812103b507be2e883c30e0105fe36f86eb1d22076a093c4e30ba21d3c2cf8126826f1584054879d0f4a1de48388f6d031a01dc051850302fe00d4597801b032a053409b81ef034a138c0f984a70b3e143400f83eb060210ac015872513e61c640e841f38a063d1c14381f3144e261c4ec8c17057e284a0f7cb2f0a063db445980a90f3a15843d281a903ee07bc09082850512080c10c81a1093e27cc115c3ab130d07be225849f0bf105fe03b812d015205fc2cf812b033a1de4286801f060210fc07b8a9712560e9c0a6803b0a0606343ce87a503de08363928719143e07ee7178e350d6e36fa0bfc077025603dc0968a97026e053401d856101521e94838904501e214ec0bf892b074e07ec7e084e3094d07ee13e81a9079208ac81e822283df0bfc745889703e20892054c3af068a3db40c680a9202e07bc03b856301c2415407a85370306112409e8a9683ef3b6c1f441ef875e063480b80a9068a240c75e81ef1eda023435d812b025a060c079803f0036036c09e853701c107be1d7818d202e02a41a28f6d03da07bc051856301c2006c82a85370ded07be0f6818d01520ebc1a3834507623db41e78f67030640642db81ea83db021c21440a983da02a475e883302b612842d641ed9d7a20cc41e815a81533af4419815b0ac216a41d78347076202a40f5c285042a04aa054c5ad1d7a20cc0ad8f67075e0d1c29c8345031a1c9427483b1093e14340f58ebd1066056c7b383af068e1b4c48190710ac227cc03b8b57089202a409083fa83d707ac34e86350dae19b403b41eb88aa0a1a0c6c18d0ef22e8a0edc3fb13e5063603d818d0f3a16340f7418d831a076c3598b9f03fe411c1a38a9e83b7287c0d1c33300f506361bf81eb00f641c45cf87090346063451e8a3f0c9a23ec72c87b70a0628e20c6c07b20e228940d181f7173e1c240c688fb0c9a289a0c6c07b1cb21ed4496864f0a0607ac3db81db031a29da0d1c1f706fe01ec7b68b9f0e1228ac52981ed00f641c47b68a510d661ed44968a450c9e06340d141f780f6162c50f87a503df038403b41ed91d2)) (q (ReplayFast.packedGroup 6 0x2be10b80410442326c05741e79b1609ec6c641ad835a37ca0efccaf196a32940fe87bd01a709b450740af8bc2177422586370a2e22ac04e80410bc6088408d80050416085c31a85c7015e042c0c78f1902b60af419a81e10f621fe440086ad1fa201d465a87bd194902be01d820b0bba18d406980d102b60cd416e81e7015d034e0ef80d28083124c2f182210bc2046c002820b042e177431a86370b7201dc218844b1cea0fa467b8017008213940ac885f018e077e0b380d8808316e42e380150a2e11dc0ef829f122e01020efc1df10023ba41de8caf1b16353c0118df68417085c11085e30bc217742ef86350c6e171c0028dab1b7a0ab46da8d85194e078c2498d491b7236ac50f8cf71b7e1b6c3028a6f14b6194434c4201890e24620ffccc10502386a0fec1fd196a32944708cbe83fb09ec0d6865d1b19078e653827b1b5907262dc89168383380413d8cbc8183030465c8d910496125412682731c323b7468c414b818e1b841c790450146052c28941ad84f6380a0d5c7990359069e1df850d0c55064e33b83c904d61be42b585f082f31e0c4f5415f9f9616c43fb828c828b3814660827b1be904d65588cbc823700147378031195d0436086858f208a2c8c793851302e60c12089cb1319c904362c788531e4e05cc0af40cf9c2e38047058d568197387c6fc8281198903061568db48153375c6e782711ba101b6216864a80d701b45b68534803b0074359807700f61654383806b05623a4431d83c90896407445880a90b2a1cdc0c982c503561b7a054c44f058a12b2035c07b00ee158c03585950b4901ae03d8509000201ac2ca80770e0e22bc39b81930152076c24786eb02362862054c59500f614240008707169623743ee8621143101ae03d807703521f9438d81c90656140c065401d80f601dc054871b03921f9419581c500d6007406040cb838a03064f58a13052e078a05eccc504f63822054c07b0176007450c406b8a121c6a00ec36f1f29000603b807b0002418400e807b00ee00045c28986803b284c00e807b00ee00045c280c0803b289c03d800104560ccc4d9864513b1004e3438f2113050006009801d00f6287c0b380770352289c34680010eca23ec72c8255144a1ed44b5400180f600043f289868027007403d80010fca287c0b380770ac6004c0d48a2700d6254c4b8814501b603244c483130c9640441a0847c80d7287c03d8077002606a4513868d003a00043f281670ac61d9447d8e5900d625944cd814501b6032450a864b125a193c23e406b80f601dc00980010fca158c035899f01b60324094864b025a0224050847d01960234817406b80f601dc00981a9144e287c34680010fca01c4083899f019204a4325812d0142032c79582e1045a380a00ec07b143e01dc0d48a2720e2116a009c07b00021f9406040019426287c03b806b015201ec3ce8a270002041c05e80130106032400e812880270dc4009868d00ee158c06781930b1e214c7bf817302f22bc43838b531f361b1c7c18c550a91033e346801d019d02f60008077143e01ac03d80a90f4602f400e879d020e289c476868d019f1a9468f40bd8ac6064c041858f1efe1c1c5788b07089a2a7432081a5034d004e0c1892f0106163c4984001943e02a403d879d02ce000405e8083123a033c38c80130e4a33ec08e8dbe819f411c5cf81ff068e043205ec001143e02a403d879d144e1de40c1818d0479000603d80db0002060c10088351d8a3d840fe820b02ca08ea000c23506e201ec50f80a90f3a289c34680770326163c16c8e8505760c2c000835904c631540678b8f10ba1c6462f40a980ee02a45d18182815316ac03d406b8b0201dc116806b09f202f4054807b0ac6114a054c0bd0fee01ec08980a90181044e03b81130352289a089ca1f0eba0b0a05ec7f7017a060c03d8167130e25ac0e0891d031a0afa05ec779143e01dc041809b00f641c4429879d01be2474512896b144e1464346899f048e21d43e18e5911fe24b474388290c9e1c6405e89b280d708b43fb8163052a01ac09a851501361de450f907110a61e7406f8a270d1a380c123885b10ea36b46ff8e59144a25ac35f892c80d70a5411687f70306044c0c6801d057e01ac28a8d14857f287c3ce81071306380a089ca850fee08047a2822d1a2632d4089891c852b058c50f87f7045a0a5403b807b057e06a451380a905871a340838e02857f01ec060c16701810a5603d8581143e41c442980df052a289c346824710ee1f042648465057e116c70842bf944e01dc2b1858f20e2287c0c98e8b1d1a42c44818e9b0b8a182415f845b1c1e1afc70642bf9b6636bc35e8db0852b3c8419686870e12091c84d81d084731ec411c89a6815f02bc4a6829513d1031637080c51d950aee74287cd061608ea15bc0771c9a2af20e5c30f13d503660e580d9101e244a15ac4450d9e02ca159cdf71c0e09ec66142ad994e0a046d542a58b5a01ea0cec19d09dd0a8652d830309610a6621880768527224c104812a850f163482241e3845a36b208dc11b109d062e0f182870316219a135c6770bda09aa147c2711be9055e0ab862a850f101c4f94285880a27ca140c3ff13e509fe27e89f284fb0fe44f9427b87ea27ca138c3f313e509a61f889f284cf0f744f9423187b627ca0eac40313e505461188dd68237) (ReplayFast.packedGroup 6 0x1f9c4d983d1012e271c09f82c10f7203344ec40cf80ee418428684f9019e1e7c33880f51156105436b40cf896600040e58a0912d628944e38143012d02be28684f9137a41f406386e1025a04fc20b8eb901ea1de45048a25012f119c0cf89c68127005444b405b818e0494370812d0d0a00d412e4053822629d2027c56308f901362218324806337c471082711c01008e71982c91bb5005601185e30bc217742ef86350c6e0014026803104323fd409881450082073c164801510b6012435b8aab007b094c72887a8802b178c00285df0bc218dc0188ff50432051401181cf0592177402081310496013431a803d05661da402486b7002a1e741ce8244809306b465f403d8bc600142ef85e10c6e00c47fa8219028a008c0e782c902661ffc46a85dd008204c412580af009a18d42e387090db600f437984770a2e167c0698776807b1b6c16486f308ee271c28b82c70f3a02ac0774031809a178c00280230bc217742ef86350c6e16e401e8dd91be238b46ca803117521fe4356804909b20bc465e8d1d119a014c0678e2e8093008c2ee803d1bb2177c71685e3000a17846f8803117521fe43568d950c6a18dc700805b0f7a07746818170807b013401185df0c6a00f40278e8b0ed21d740248da51b0a36f46d68dbf00b6025a024c635009e283c1368e8b0eba01343b485e3000a008c2f085df0c6e16e42e384d905e239d41f48ccf023612cc02381c10126201c405880d1dce1d447e881e1009237746a58ddf0c0a1b6c1818714838336246cc8d471b360bf43f0409383ea07e43028ddf05f23562027c03d0bc6001401185e10bbe18dc2dc85c7012613641788e75199e046c259804f0382078c0298d0f1a3e17fc68041e39b1236646528d971a8e0a046c88cf71b3617f417e82e480a7014c65f8ddb119a0a0471a8cf71c3107066c58df300a63442027c8071dce07840e088071dce07844068fd1009237746c48cab1bb6343c6a582810c7e09e40278dd519ee377a024c2c91982012469040938bc6001401185e10bba177c0f188071dce024c6d541e38046178431b81dc83bf079c65241dd9b4a36ac6c28dad04d2016c1db84f51b6a20446a482f31b7e138449c403d809a178c00280230bc217742ef86350c6e16e42e3824b044613640ee87f90d5a1d7c0f1810b03be082c12581dd0ff21ab401e8d890f7a374201ec10b049607743fe88c30ff21ab40f487bd1bce381470182c900a61adc26a8ff71a262aac6758431058e00f20f4c10b1b3236346cb82c908ae1adc6828aab03d23c3a0efc5b909b23a2c50787690eba09b40ef8d891b3236346cd86030db61c4438782f305fa12cc1dd8d4683c7171c2ef85dd0bc2008c2f18005049607743fe8f6f0ff21d7c35685b90c6e088c26c804d0c6a08040f181fd041709b429f82768403171c2ef85dd0bc2008c2f18005049607743fe8f6f0ff21d7c35685b90c6e088c26c804d0c6a078c0fe8277024207fe225807683fb0a9c35b8e030f7a365a0f1ce8b141e1da43ae826d0546077c1ce8d8883bf1ef47038dd11c0a0bec3028ffa83bb024c0ee81c19de6373a0b8c26d141e38aa026c5e10bba177c31a863700f622fc02682191fea051402080bd0e7e04c43608ae88263078c6d540bd817a37e2026c6370c6a008c098804d0c6a17742ef88bf0be9024e01880930b922ea46de824b1c5904ce002811b028a2ea40e741318bc600142f085df0b72171c6fc8d9d1da200c40f087f90d5a04c476f87cb141e09b43de8e0909b233dc06541318d5a177c71d85dd1c6216e42e3885b1c6e180431f8053115a349436d82f11c7a382478e8be6822b3bdc31340d38506283a067c7691d1503060e38986812f204417d86050db61762009c013143d01d601883bc809b008c1d8403b8c0a1b6c15040238416085c11085e30bc2177431a8637000a046c01180410baa1fe435681df0c6e18d42f08221042e082c2f18005012e00ec01185df028a046c2ee80410baa1fe4356804d10023ba413d8d33053213ca026ccaf1b16379c32e87bd01a637ca011c0970076178c002820b042e08842f085dd0bbe18dc2e38493009a37c46578d8b1bea34c46a7824b0262008c0a38df708ee1374289404d812e0f5c01d84f90bc600142ee85df0c6e16e40268e2d019e080469c404d842e025c24980c1009a00ec2f182210bc2046c002820b0bbe18dc2ea88011fa23ba408a8074809b01340258d46822b16e42e3811500ee10c41de82f119fe121c5f540c1812e00ec2f18221000a177c6608c990402327a04bc5e30442178408d80050416085c2ee85df0c6e16f42e3809703fe030465e8cb90baa11fc4008ee905320ef2060c097015e0a046c88e170baa1fe4356865d1c323b7468c842314be1f3c06082f30c0a1b0470e8fbd0195025e0578df1195e362c2ea87f910021ab47e8865d1be63b7404b8d10815f02bc6f68caf04fa379a057c0af050209ec6fe40af996a09a465c403b807601da020c1c11be100ee02085e30442178408d80050416085c2ee86350c6e171c225803b02e2145c28980af1156138416281331f3e0274159812b0036217c15e8335008e078414887f904da1ab40ef8bad03cd05c621885c708ee05c40f381fd100e19740d68a0f04da1ef47008de71d5617520feceb31dce0ef42ea8df082e3171c657817103bd))) (q (q (ReplayFast.packedGroup 6 0x389c1388df6838336341388d8a836b34cc1388d3080c705fc0678062819b06d406641bd882620fc09541bb82ce06220dac1b51bde09a46ff41b5819a24140eb8de6832f008c0cb8e7c819b37b46fe82711c2901ee066807a821b043403d41b39d6e01ea0d5c1ab00f5069e0d3807a812f025c03d419d833a01ea0d8c28700f506a60da807a81bb037403d41a5915601ea0abc15700f50686464807a833f06a403d40db81b601ea09cc13900f501c6038807a831b415403d40f581ea01ea078c0f100f502ee05d807a81f703ec03d4141828201ea017c02f00f505c6155807a82cf411403d41618bf201ea0a8c71300f50386070807a829f1f9403d414b929201ea0a1cca300f5047e830807a82373d9c03d40f7a01a01ea079c84f00f503ae281807a81d33ae403d40e78b3e01ea06bc50900f5033e2b0807a8187163403d40b98b1e01ea059c7a500f502be2d4807a8147169403d405b8b4601ea027c5a100f501262b3807a8047158c03d400b8016287a009c07b00ee1acc2fa81790cee199c4648a26801b413c03d400b80f601dc359805b001604b4006811f0002004c0118167009236ec34881c502e1012603d819f05961054822402380b600340ae807b00ee047c0e0401380f601dc006811f0002016c044807b00ee002c096801303b6111411b80b3001a046c08f800102561acc0b382cb1d462f8c5f286eb0f7611d43f28108802701ec03b800d023e002c09585b500f6003403b800b023e04ac06b823700d2000409680c900b61acc1f681a520f6022403d8077001a047c000800b025a059c05c400d80f601dc005812d018604ac2b18145001a162c822801300d2134424190bb1dc6152403f8236802701ec03b800d0a06158c82a814500161acc0098015012603bc024868d0d22289c0e2832d019d004e03d858b025a030c09586b303b6053c222843d0b7216ec11b840b0099003602780770526002c0968ca71b5a04c426184450019002e046807b0026016c03b86b3028a224c005861f009e2f8c6d6890504e2008c6da8dab0b1e05740f68083046e041c507907b003a0f4a041c727205d013e000804f10ae0712027c001019d002e00988930002016c03b800b0c9e003402780231bfe088410f8dd1000a3b1c1ce824b1325013e03d80130002016c03b85630d663dfc0ae81c502ce08e414b844b1d8e25740e1821f1211003603d805b00ee1acc6d68db7004616ac00a8093021a07ec47287188017004c449805b001636e46d68db7001a008e11681ac801b1774359815d1d260abc47280b8801701ec009800100b601dc359800b0b5605740e2877904720a5c05f895d13da1a440d8400b8016004c449800100b606b41168dff1c0200340b882af0d22380a006c07b0026224c03b805b035a08b46ff814500e6158c00683b303da11140c2843b050a04a443280df0b6e21cc23682470a921a342c68a26801b01ec2ee805b002606b4000822d112601dc2b186b31bce003406f8121089214e407a87791d26109c04980af0eee289a006c00100b601dc0948d130192087c011800512f20204051822101d203ac0d9812f1ba200346a88fc31a65004e02d8077009e030c05b812116be004c09140799a3a38847008457012638aa01ecd091b5a36dc22b808280470a7403c401380f6013c09080770ac6130400980f70192030c2c5850320aa016c35990630a960634011885b1d163a340a78e9b1f7a068444580311f1613dc30a8f2f1ca207c4002803d1bde36dc6ff86251b2500f635f8d2f141225ac0a189c680470a241458347042a0ea2009c07b00ee013c06180b702422d7c064856320aa1de42c5850309821acc0679063144e152c00981070626404447f88cf00460694327826109b21b146f982711c05008e6dd86b31c5608dc10f822102c2001401e80230496263a067c05b0245020e0498dba809f01dc041842d009e192c0438af2809f013c02d808982ba048a041c07b0a06158c2608eb9089a07b4817404f80f601dc09480df0ac641543bc858b0d66418c51380830a96013c0c680db0112109c552874b0b5d022603d85631d72113454e81ed029d013e03d81290a06158c26080890c960284027902f1d7102e64c18dba815f06f43a5897880b701ec03b85630d66417c83e805b137a055406386e1068a0d1c0968129006a01740a5858b0982415428180e7208a1ea40678f9f015e03cc05c8bf10cca0cdc0a8414b80f601dc83e905f0ac61acc0dd807b00ee1b84063812d00b6158c0e184490a7210b40a5864a8387105c3fa40b380f604b40958175208a02cc034858b088a076411b41c18002048a0d6c00112ca27940e18980833f01ec2b18609055e392435541719776269a0b3c6b300ee032411c41478986330a0a2c07b003e1de44b341338d3a1b42092cd4f1aa209c46aa411b883e01ea089cd4d0972374a081c25f044d03be0f68d2c8023004400780331631034e0b3807a819f031c342864a819b040c4584015802a3a4a004c8470012051a057c0150c75008646e8020812f142c000807720c2289c04b80cd0396284c057896b13d6070c4c3815d136623b41c780df019205ac4cf40cd8a160334509409780ee4184285850d09f2284c04b80cd80ee00bc3cf84e7019d025e0008a13144e01dc0e58a09144a27ac48e8a19018239342c7899f0536) (ReplayFast.packedGroup 6 0x44c6c78d7105920ca2007c051001e187c08c8015198a356c5588df919ee38f401d80271c7500ee02d851309663fd401d8d9c80b7046c1f24015801e187c08c8051003e356c2f986130c36185c3b88cc5156237e46308e371b3a38f400a8e3b14b6289c2e586db100e05bc34488d8802b16e42e0849d213e1bfc28983cd03ca06cc21d84d6801f3314028801f1ab63184714805b040a34f403b800f1c12005471e805d0c1e06dc6ce405d801e1f240fd817f023607dc0d384f6802b007c6308077001e3824305801503f605fc08d81f709a61bac6968d6d1c6233f407f800504a2267a02dc0511ab637e405e80250c1a3fd473a8cf705e236742598e3d1a4a0c0c52d88391016038c0b6405183e2032c0288e1f1c52075466240519cea05fc08d805b00463c32007cee31cea003c08d8d2c8093021c79740358ef20c841d883a113d500be02480a2804301242828289068e0082008c51300221de40f181410162074c40d8f7c8023002c28981af0022127c2478a13157a00bc0738034805f18840c886eb0169004607c8031005e076c0088033002e000415b80d880230334289802f0062284c03b8011019e076c0238cc901d210b4028806100ba050c72686ef20560a4202ec00f002e04ba028c031019a144c0ed87dd163201440da401183b6017478788dd0fba0044048822d1bfd00c6005802f83b601dc018802e808f06fc67540139426004c01ac22d1c11004e066803503b600bc50f80010a26033c037817903261f54513811d0026068201ac0cd03c6144a018c0cd0a26078c05980f913d60e740668513019e076c040803502522a5c0038157028a11b42a4807f0062061c07c80a90436010e1038004806b033428981db03f604840628ceb006a0c9c0da403583b60484074842d0302078c059844b19d6061c04380f90216033435984a1029a071408e8c35008601b413683e1000900be01a8033002e07ec01a88dd00ba344c0008abd005e0544352402f819a144c450802f01ba00d446e805d00be0184023843100020334289847703f6047417980d103de379c6ff8d131b1a173407286a503ea0c64403821b1d6601d400240d1806a237402e81fb01a2344c08b8dac81a30334289803511ba017402f8191003e07ec70480e7020200c4000811d01a2037449a81110632086c002824b1b59044649a81d7144d04060928477019a10fc09d8491060200140e28919036900d600080cd0a2607ec074844b19d610b433a8671006a03740a98101023a06ac0888e09144e2c6466486cb0a0a24d40ebc913121a1a940b5411d8cca0cdc054411183de344c0888dac806b000455e81fb19d6005c01a81b50336241c08e8dac837f33cc1388ce883770a0c49941838e4a060c10685c48363198c0d8872b095d06e60f180fc834f35ec31640438172010a0d0ce49034101b603680e882cb08bc2808f5a818702cc0054007832a001c54b81648147030c051413980460632062c0c5018e069c07840638072023c03082251ada018c50940dd827200d45518f0f0371005e05c8f0f011e06fc00b80dc836311bc2358512834b11c40ee406381ae018a07ec51301e1014e12d80fd00a5025e03b809702cd05d622b8d0e82b70b540ad416f8bee188c7b48a5a81e71824121404383b23c9a01fc03f008603ca0afc04b0549051e0a38e2682b3079c0c641358002286205ac0cf032218845e78549007e02d2097c001157904667148e0909863312087c0d7052503160678afd085a031204ac2752069024e0f683d28097025c00540418126012c02080951e1a008c696803f1622046408780ae823332f40258e0104fa385a087c0930096010404a8f0d004634b401f844d0a8a010c65e8c4f01aa03cc67a8d39033604644834095821e32f413e80951c2d043e0258e0081ab039c077812d03da123c375889e812b035c0fd4093809632f471084c31c0101be00085f4809701bc02581351c4101be3068ff5199e0bc40378d1d012606e4145812b0d4901be037810b1cea05fc30682f11dc6043c057804900460352037ce75023605fc2598ccf1dc63fd415280af19ee01247178159197a36546ab8d3906060252025c04b1c4237c473a8ee3001e03ac69640598d5e01f2025ccbd1be2075470b806f0966035c26e84df1ada38bc6ab80051cde3fd402585cf1b2a0c0c52d880710163b9c78881e11f8e05bc15e8d39025e0162037c06f1b2a08241958cf70b6234746ab8e2f1c5609e418189b302be27620a3c1471c0d055e07381e281f3075c6db40f180ee07cc0dd800102460a940ba81b1144e06ec000877903e603c401c80f7018e055c07c81a513d500de01b831f066d07ee1168a1283f302cc15241bb82ea03c40bf80eb037507c670f8cc504fa38220c1c2b903061c9409e884d08e507a60ca846d0dd506964cf8987167e26ca0bac0f1025a06940f482a5001602cc0f68175113e031c1198122834b033c0118e6881e3002c0f880f1054a1b3c0d2807683e303340f381e9814605fc14941e7804601da0f1c1e3023600020f1c2a50236083c15281e301ea033c03b8afd0245078e05c82a5015e033c28941dd88da144a042c085125907660b98b40836b06d469b412781e6049c58c41d79b5a09c46d541c59c4a0a3c7024091838a09c46d68d33012233aa0e2cce91b56024469841c39c0e)) (q (ReplayFast.packedGroup 6 0x26cc1e886651585002612b800782fe000400180b91711001648e800380060014004800b00ee012c00382a50d9605840638122800f000c003800a8013002c004863900050026004812d0006002c36886d500ee012c15a4009811a000a002c077000a07ca003c04b03f100160258003801e000c3bc801f01e2013c0408087000a00cc14984d121761524003818101420022003c0f1001e000c00289170b7e0a4c06b808109060cac3bc801f009e09bc01980190ee6001c05f83fd002200343d440118192053c06d864a800f03c40078003009e1de400f8005052600cc48b85bf0ee6030c00580f1001e000c002808701023b8c14980070ef2007c0278033217613442a484830da210fc09480df006603c4007800304ae020400284831dc61b44327804f0296022400780030ef203c4002829301ae004400b8a250e7223a472b8a27163626ca00bc00f00061de4513899f02d626b2008c00f00061de456380851465001e0028ff501e20cac00780811dc6000c027826f000e03dc0a4905f1e3200dc0aa400f800a03c4096812b013201a476e801105260cac7fa84d1044e08a409b801b002e040c007401785a60b7c09e4011800a2e940954005800a002a004c09d0251001600380110062076c0108087016600140908077018e02dc5af8122800b004400381db004203e4359810b00121b2c002821b042202a41ce80170462099c0118271038202546f940238216388c6a18d92802f03c4008800703b6008407c8005043602a41ce821100121b2c01886b30216380c6c68d4304ea015c15481251046138435680ad038500160028007002201dc023818701f209244cf4011802203f423b81fb00761b3c36680070216379c6d68e011c06005c0028023042632d40ef8025092d005e0038de70ba636b414c8114802300ec05986cf000e0044110821f0046005c225825b004e096453a8c87073a29b200bc0110046088410c807301e2035c01d80b30d9e1b3430f86b309f2042c05281210516005c13b8079007a0e741258495151a295c016818b07fa2a2a011c21f0009004601d86cf0082001c09880b300ee40944f5839d039e0874021400983fe001e03b803501e2001c019814503da150c041862d034a02dc0c0400781e2051401a803301c21de40f68029004600240cb872b000e144c6b68093031e16f4008800b023e1b440b28687008a012422681290a8e037c04f81bb0b6e08940ad81771f7a13dc0b18a27047e261a024c43d0dd601341a98b2e808b001c00580f10066038412b8779076613e44de86e1027e28944e3848d14110046019817d02f640744634007806605143958009000e003e368800a800f00cc0a28197006a03c40c081e90252037c0118081000e15242158427093e1b841e480d70e563fac014800909f21a1c022815d00e2004408f81fb0266060c23988950e12058c00781ac808b04a406f803301c2008c084810d008a052c00540458d0e1de408380b303f609945138719143a118c3b14035806607b40a28029001203c4096812b01920984005811f0da200d43758195000e16dc03384db0452089c6b6804501ae0cc438c8fcf028d00d6004812d04c2002c368811f025607b4078848f034a024c2db8bca806703c40bf815701f900a6078810f0392024a004c0f101de035c0de80770bc2002c07880ef0c5e13ac06b81fb091e055c1028033005200245bf86ea8067002c2f080328013178400580f101de18bc275848f02ae01dc0cb83cb01ae07ec24e8477040a042c01486eb03d20d3c1a48c3d03022c140048ba1043a0bac8404029933e03bc06780f1093a002c317820502ae1784275807703623c0c2a380d703f6080c10f821d008203540144033806604b40648cc680671b6410f887e805300a401a8db3049e33ba014cce3049e368a007c581126e0742001c00f0005009e2258052802f37440ba8dda8007005c005800300ee047c0e54021802e002c00186d700ee008c338814b0395005e005815f054a078c2898015835201da007c1e502be06340dc4003854a012c00180271bf1000e00780150532000a00ac4df0371000e70482711c52000c1108de0800738241388e29043e00142ed8dc10216000c67e812103c6349410c8513073a015449f8d9d02fe181c799862501c240d41208e310d66126a001cdc1001e042c12480290ffa1f640f180030332066c0248d3c802705f4060400f8076005400782a501ea01dc01180e9088e063401981690026005c0a0800104323c3c55e80f3056e0f040108dc1022231944d3403b82b206e201cc0e100ed00560078015004f06e40bf811b01c2062200ac027001e00e4206808f1e1e018400a82210076014402d80591c11016e6af81390fe90166007840d033a07ea01dc00f0072023c2068fe9033a00ea028c0511ae234d46c78d171c26383402c8db280a301446928d3d1b3a38ec0028dc100b301643ed40519c8a34a46cf8d831a82371403e8607150d00560078039011e01840138015023606141124015802a003c0138d5b000a0a947f5851308ee34f448c8e3a802b003c01c840d109a023c030802700a208140ce8e1f142607ec00a8e1280a3003c04780610449009e0078d6d0236086c013840d093e1bc4509403b83f63822013c00f043e018c20682111ab61bc47f58c311bc100566ad827f0972) (q (ReplayFast.packedGroup 3 0x2c0558b0f0176007451289c7177a029c4ec8009005d003600180ed0015000e001800104aa026c09a8a1f144a01dc0be819f13b203ac5138a09172623ec72c87b71ca2271a005ce9d0009002600180070d0a24c403d8b0f00ca40740be817301f6144c0358b59020a00fc045842b089600ac07a40018012000400589ea8013002c00481a313d500260058009002a2732005c0050016004c003800500ee059c04b81450016071c006851312d606444c38b4b029e07ac0b98b59024d00360e6800480172764004c007001202cc01c4009800624744f58003000e0bcc00480c100ee286408f8e4d144e072c4cf87e70536) (ReplayFast.packedGroup 2 0x600140008007033e01da000c0050002000a002c1e500061de40024001800217d2003c0011d4d001600380ae8007000c0048f970009002600280030182034c4f54003800627ac0008003001600344cf8a1f0012289c829817114490026000800500ee287c006899f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31623 : (runProg 6 (evenMask 217) (s31623,get4 s31623 0) p31623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h76 h80 h84 h88 h95 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s31623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z968 84),(R (R Z5027 u12 12) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1834,Z6518,Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R (R Z7771 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3716,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1190,Z5521,Z1190,Z1190⟩,⟨Z2151,Z6692,Z2151,Z2151⟩,Z2784⟩,⟨⟨(R Z348 u103 103),Z3885,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1377,Z5988,Z1377,Z1377⟩,⟨Z2253,(R (R Z7060 u40 40) u104 104),Z2253,Z2253⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z560 u76 76),(R (R Z4931 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1536 93),Z6200,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7551,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1035 84),(R (R Z5052 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1867 u104 104),Z6558,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2649 u60 60),(R (R Z7803 u40 40) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1221,(R (R Z5578 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2178,(R (R Z6798 u40 40) u104 104),Z2178,Z2178⟩,Z2820⟩,⟨⟨Z380,(R (R Z4750 u12 12) u76 76),Z380,Z380⟩,⟨Z1413,Z6038,Z1413,Z1413⟩,⟨(R u45 Z2303 45),(R (R Z7149 u40 40) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3046 u124 124)⟩,⟨⟨Z715,(R (R Z4964 u12 12) u76 76),Z715,Z715⟩,⟨(R u16 Z1625 16),Z6366,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2473,Z7629,Z2473,Z2473⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5208,Z1095,Z1095⟩,⟨Z1967,Z6594,Z1967,Z1967⟩,⟨(R u49 Z2687 49),Z7831,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z285,Z3811,Z285,Z285⟩,⟨Z1316,(R (R Z5740 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2206,(R (R Z6860 u40 40) u104 104),Z2206,Z2206⟩,Z2855⟩,⟨⟨Z469,Z4853,Z469,Z469⟩,⟨(R u29 Z1481 29),Z6084,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2323 109),Z7282,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3179⟩,⟨⟨(R u16 Z779 16),(R (R Z4984 u12 12) u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1750,Z6416,Z1750,Z1750⟩,⟨(R u113 Z2512 113),(R (R (R Z7666 u40 40) u88 88) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z5434,Z1141,Z1141⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z6626 u40 40) u104 104),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,Z2762⟩,⟨⟨Z308,Z3857,Z308,Z308⟩,⟨Z1348,Z5859,Z1348,Z1348⟩,⟨Z2225,(R Z6981 u88 88),Z2225,Z2225⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z511 u76 76),(R (R Z4912 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1504 29),Z6130,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),(R Z7501 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3232⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5003 u12 12) u76 76),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),(R Z6460 u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2551 113),(R (R Z7711 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z972 84),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1846,Z6532,Z1846,Z1846⟩,⟨(R u113 Z2602 113),(R (R Z7775 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z180,Z3722,Z180,Z180⟩,⟨(R (R Z1198 u88 88) u95 95),Z5531,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2158,Z6702,Z2158,Z2158⟩,Z2789⟩,⟨⟨(R Z352 u103 103),(R (R Z4734 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1388,(R (R Z6000 u40 40) u104 104),Z1388,Z1388⟩,⟨Z2269,(R (R (R Z7110 u40 40) u88 88) u104 104),Z2269,Z2269⟩,Z2999⟩,⟨⟨Z564,(R (R Z4935 u12 12) u76 76),Z564,Z564⟩,⟨(R u29 Z1564 29),Z6218,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),(R (R Z7580 u40 40) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5056 u12 12) u76 76),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6566,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7807 u40 40) u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z263,Z3762,Z263,Z263⟩,⟨(R Z1226 u20 20),(R (R Z5635 u60 60) u124 124),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2184,(R Z6822 u88 88),Z2184,Z2184⟩,Z2835⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4774,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z6050,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2310 45),Z7162,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z719 u80 80),(R (R Z4969 u12 12) u76 76),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R Z6371 u40 40) u104 104),(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7638 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,(R (R Z5244 u60 60) u124 124),Z1107,Z1107⟩,⟨(R Z1972 u104 104),(R (R Z6604 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2719 113)⟩,⟨⟨Z289,Z3825,Z289,Z289⟩,⟨Z1322,(R (R Z5751 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2211,(R (R Z6893 u40 40) u104 104),Z2211,Z2211⟩,Z2867⟩,⟨⟨Z491,(R (R Z4891 u60 60) u124 124),Z491,Z491⟩,⟨(R u93 Z1487 93),Z6092,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3183⟩,⟨⟨(R u16 Z786 16),(R (R Z4989 u12 12) u76 76),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1755,Z6424,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R Z7681 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),Z5442,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),Z6638,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2770⟩,⟨⟨(R u39 Z315 39),Z3873,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1355,(R (R Z5869 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2233,(R (R Z6993 u40 40) u104 104),Z2233,Z2233⟩,Z2946⟩,⟨⟨(R Z533 u12 12),(R (R Z4917 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1508 29),(R (R Z6140 u40 40) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z7517,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3242⟩,⟨⟨(R u84 Z923 84),(R (R Z5008 u12 12) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6472 u88 88),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2555 113),Z7734,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1018 84),(R (R Z5043 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1853,(R (R Z6540 u40 40) u104 104),Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z7793,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z3730,Z194,Z194⟩,⟨Z1204,(R (R Z5539 u60 60) u124 124),Z1204,Z1204⟩,⟨Z2165,Z6710,Z2165,Z2165⟩,(R u39 Z2797 39)⟩,⟨⟨Z356,(R (R Z4739 u12 12) u76 76),Z356,Z356⟩,⟨Z1396,Z6018,Z1396,Z1396⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7129 u40 40) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4954 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z6256,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),(R (R Z7605 u40 40) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3289 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1062 29),Z5144,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1924,Z6574,Z1924,Z1924⟩,⟨(R u84 Z2664 84),(R (R Z7811 u40 40) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z273,Z3773,Z273,Z273⟩,⟨(R u93 Z1286 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,Z6841,Z2188,Z2188⟩,(R Z2839 u103 103)⟩,⟨⟨(R u1 Z408 1),Z4804,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1441 84),Z6062,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2315 109),(R (R Z7249 u40 40) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z724,(R (R Z4975 u12 12) u76 76),Z724,Z724⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),Z6384,(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R (R Z1657 u80 80) u88 88) u95 95)⟩,⟨(R u49 Z2492 49),(R Z7655 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,(R (R Z5310 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1976 u104 104),(R (R Z6612 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2738⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨Z1330,(R (R Z5787 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2217,(R (R Z6924 u40 40) u104 104),Z2217,Z2217⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z503,(R (R Z4902 u60 60) u124 124),Z503,Z503⟩,⟨(R u93 Z1495 93),Z6102,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R (R Z7362 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3202⟩,⟨⟨(R u16 Z793 16),(R (R Z4993 u12 12) u76 76),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1761 u97 97),Z6434,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2527 49),(R (R Z7697 u40 40) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3355⟩⟩,⟨⟨⟨Z139,Z3679,Z139,Z139⟩,⟨Z1153,(R (R Z5470 u60 60) u124 124),Z1153,Z1153⟩,⟨(R u109 Z2122 109),Z6658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2774⟩,⟨⟨Z328,Z3877,Z328,Z328⟩,⟨Z1359,Z5939,Z1359,Z1359⟩,⟨Z2238,(R (R Z7009 u40 40) u104 104),Z2238,Z2238⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z537 u12 12),(R (R Z4922 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1528 93),Z6162,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z7538,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3259 u95 95)⟩,⟨⟨(R Z934 u81 81),(R (R Z5015 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1820,(R Z6488 u88 88),Z1820,Z1820⟩,⟨Z2574,(R (R Z7743 u40 40) u104 104),Z2574,Z2574⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1025 84),(R (R Z5047 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1860,Z6548,Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R (R Z7799 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1211,Z5568,Z1211,Z1211⟩,⟨Z2174,(R (R Z6756 u40 40) u104 104),Z2174,Z2174⟩,Z2809⟩,⟨⟨(R u16 Z364 16),(R (R Z4746 u12 12) u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1407 u95 95),Z6028,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 Z2297 45),(R (R Z7145 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3038⟩,⟨⟨Z671,(R (R Z4959 u12 12) u76 76),Z671,Z671⟩,⟨Z1617,Z6270,Z1617,Z1617⟩,⟨Z2435,(R (R Z7609 u40 40) u104 104),Z2435,Z2435⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u40 40),Z6586,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u84 Z2673 84),(R (R Z7815 u40 40) u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z281,Z3795,Z281,Z281⟩,⟨(R u93 Z1299 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,(R (R Z6856 u40 40) u104 104),Z2198,Z2198⟩,Z2847⟩,⟨⟨(R u65 Z446 65),Z4816,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),(R (R Z6072 u40 40) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R (R Z7267 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R (R Z4979 u12 12) u76 76),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R Z1735 u33 33),Z6406,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2506 113),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1128,Z5421,Z1128,Z1128⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z6620 u40 40) u104 104),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z2754⟩,⟨⟨Z297,Z3850,Z297,Z297⟩,⟨Z1343,(R (R Z5814 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2221,Z6970,Z2221,Z2221⟩,Z2893⟩,⟨⟨(R Z507 u76 76),(R (R Z4908 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R u93 Z1499 93) u95 95),Z6120,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u45 Z2336 45),(R (R Z7375 u40 40) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3208⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨(R u39 Z1770 39),Z6444,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2531 49),(R (R Z7707 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3375⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3684,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1167,(R (R Z5496 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2138,Z6668,Z2138,Z2138⟩,Z2780⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨Z1368,Z5974,Z1368,Z1368⟩,⟨Z2242,(R (R Z7013 u40 40) u104 104),Z2242,Z2242⟩,Z2989⟩,⟨⟨Z555,(R (R Z4926 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1532 93),Z6184,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R (R Z7542 u40 40) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3264⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5022 u12 12) u76 76),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1827,(R (R Z6502 u40 40) u104 104),Z1827,Z1827⟩,⟨(R u49 Z2578 49),(R (R Z7747 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z969 84),(R (R Z5028 u12 12) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1838,Z6520,Z1838,Z1838⟩,⟨(R u49 Z2589 49),(R (R Z7772 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z174,Z3718,Z174,Z174⟩,⟨Z1193,Z5522,Z1193,Z1193⟩,⟨Z2152,Z6694,Z2152,Z2152⟩,Z2785⟩,⟨⟨(R Z349 u103 103),Z3886,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1380,Z5990,Z1380,Z1380⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7087 u40 40) u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z561 u76 76),(R (R Z4932 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z6202 u40 40) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z7556,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5053 u12 12) u76 76),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1869 u104 104),Z6560,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7804 u40 40) u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z244,Z3758,Z244,Z244⟩,⟨(R Z1222 u20 20),(R (R Z5605 u60 60) u124 124),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2180,Z6809,Z2180,Z2180⟩,Z2822⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4753,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1414,Z6040,Z1414,Z1414⟩,⟨(R u45 Z2305 45),(R (R Z7150 u40 40) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3047 u124 124)⟩,⟨⟨Z716,(R (R Z4965 u12 12) u76 76),Z716,Z716⟩,⟨(R u16 Z1626 16),Z6368,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2482 u104 104),(R Z7634 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,Z5217,Z1098,Z1098⟩,⟨Z1968,Z6596,Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z7832,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,Z3813,Z286,Z286⟩,⟨Z1317,Z5742,Z1317,Z1317⟩,⟨Z2207,(R (R Z6861 u40 40) u104 104),Z2207,Z2207⟩,Z2858⟩,⟨⟨Z478,Z4855,Z478,Z478⟩,⟨(R u29 Z1483 29),Z6086,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),(R (R Z7312 u40 40) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3180⟩,⟨⟨(R u16 Z780 16),(R (R Z4985 u12 12) u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1751,(R (R Z6418 u40 40) u104 104),Z1751,Z1751⟩,⟨(R u113 Z2515 113),(R Z7671 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),Z5436,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2003 39),(R (R Z6628 u40 40) u104 104),(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2763⟩,⟨⟨(R u39 Z309 39),Z3861,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1349,(R (R Z5860 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2229,Z6983,Z2229,Z2229⟩,(R u113 Z2934 113)⟩,⟨⟨Z512,(R (R Z4914 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1505 29),Z6132,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z7503 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3234⟩,⟨⟨(R u84 Z920 84),(R (R Z5005 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1799,(R (R (R Z6462 u40 40) u88 88) u104 104),Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z7716,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,(R (R Z5040 u12 12) u76 76),Z979,Z979⟩,⟨Z1847,Z6534,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z7776,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3725,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1199 u88 88) u95 95),Z5533,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2159,Z6704,Z2159,Z2159⟩,(R u39 Z2790 39)⟩,⟨⟨Z353,(R (R Z4736 u12 12) u76 76),Z353,Z353⟩,⟨Z1389,Z6008,Z1389,Z1389⟩,⟨Z2273,(R Z7111 u88 88),Z2273,Z2273⟩,Z3015⟩,⟨⟨Z618,(R (R Z4936 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1565 29),Z6228,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R (R Z7589 u40 40) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5070 u60 60) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u109 Z1905 109),Z6568,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z7808 u40 40) u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z267,Z3763,Z267,Z267⟩,⟨(R Z1227 u20 20),(R (R Z5647 u60 60) u124 124),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2185,(R (R Z6831 u40 40) u104 104),Z2185,Z2185⟩,(R Z2836 u103 103)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4799,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z6052,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2312 45),Z7169,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3051⟩,⟨⟨(R Z720 u80 80),(R (R Z4970 u12 12) u76 76),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1654 u88 88) u95 95),(R (R Z6372 u40 40) u104 104),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7644 u40 40) u88 88) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1108,(R (R Z5282 u60 60) u124 124),Z1108,Z1108⟩,⟨(R Z1973 u104 104),(R (R Z6606 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2720 113)⟩,⟨⟨Z290,Z3826,Z290,Z290⟩,⟨Z1323,(R (R Z5758 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2212,Z6896,Z2212,Z2212⟩,Z2868⟩,⟨⟨Z492,(R (R Z4895 u60 60) u124 124),Z492,Z492⟩,⟨(R u93 Z1488 93),Z6094,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R (R Z7345 u40 40) u104 104),Z2329,Z2329⟩,Z3195⟩,⟨⟨(R u16 Z787 16),(R (R Z4990 u12 12) u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1756,Z6426,Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R Z7684 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),Z5460,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),Z6640,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2771⟩,⟨⟨(R u39 Z318 39),Z3874,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1356,(R (R Z5870 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2235,(R (R Z7001 u40 40) u104 104),Z2235,Z2235⟩,Z2964⟩,⟨⟨(R Z534 u12 12),(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1509 29),Z6142,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),(R (R Z7523 u40 40) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3245⟩,⟨⟨(R u84 Z925 84),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1815 u97 97),(R Z6476 u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2556 113),Z7735,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1854,Z6542,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z7795,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3732,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1205,Z5541,Z1205,Z1205⟩,⟨Z2166,(R (R Z6723 u40 40) u104 104),Z2166,Z2166⟩,(R u39 Z2803 39)⟩,⟨⟨(R u16 Z358 16),(R (R Z4740 u12 12) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1400,Z6022,Z1400,Z1400⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z7137 u40 40) u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4955 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z6258,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),(R (R Z7606 u40 40) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1065 u17 17),(R (R Z5145 u60 60) u124 124),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1943,Z6576,Z1943,Z1943⟩,⟨Z2666,(R (R Z7812 u40 40) u104 104),Z2666,Z2666⟩⟩,⟨⟨Z275,Z3774,Z275,Z275⟩,⟨(R u93 Z1287 93),Z5662,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6842,Z2189,Z2189⟩,Z2840⟩,⟨⟨(R u65 Z434 65),Z4809,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1444 84),Z6064,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2316 109),(R (R Z7257 u40 40) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u16 Z729 16),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1712,Z6386,Z1712,Z1712⟩,⟨(R u49 Z2495 49),(R Z7659 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1117,(R (R Z5311 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u39 Z1989 39),(R (R Z6614 u40 40) u104 104),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2748⟩,⟨⟨Z294,Z3843,Z294,Z294⟩,⟨Z1335,(R (R Z5799 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2218,Z6948,Z2218,Z2218⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z504,(R (R Z4904 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1496 93),Z6106,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R (R Z7370 u40 40) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3205⟩,⟨⟨(R u16 Z797 16),(R (R Z4996 u12 12) u76 76),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1762 u97 97),Z6436,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2528 49),Z7704,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨Z1154,Z5472,Z1154,Z1154⟩,⟨(R u109 Z2128 109),Z6660,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2775⟩,⟨⟨Z329,Z3878,Z329,Z329⟩,⟨Z1360,Z5954,Z1360,Z1360⟩,⟨Z2239,(R (R Z7010 u40 40) u104 104),Z2239,Z2239⟩,(R Z2970 u60 60)⟩,⟨⟨Z550,(R (R Z4923 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1529 93),Z6164,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),(R (R Z7539 u40 40) u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3260 u95 95)⟩,⟨⟨Z936,(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),Z936,Z936⟩,⟨Z1821,Z6496,Z1821,Z1821⟩,⟨Z2575,(R (R Z7744 u40 40) u104 104),Z2575,Z2575⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3538,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1029 84),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1864,Z6552,Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R (R Z7800 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3738,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1215,Z5573,Z1215,Z1215⟩,⟨Z2175,Z6766,Z2175,Z2175⟩,Z2815⟩,⟨⟨Z365,(R (R Z4747 u12 12) u76 76),Z365,Z365⟩,⟨(R Z1408 u95 95),Z6030,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2299 45),(R (R Z7146 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3042⟩,⟨⟨(R u16 Z682 16),(R (R Z4960 u12 12) u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1621,Z6272,Z1621,Z1621⟩,⟨(R u16 Z2454 16),(R (R Z7610 u40 40) u104 104),(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3586,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,Z6588,Z1956,Z1956⟩,⟨(R Z2675 u124 124),(R (R Z7816 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z282,Z3797,Z282,Z282⟩,⟨(R Z1304 u81 81),(R (R Z5706 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2199,(R (R Z6857 u40 40) u104 104),Z2199,Z2199⟩,Z2849⟩,⟨⟨(R u65 Z447 65),Z4822,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1469 29),Z6074,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),(R (R Z7270 u40 40) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R Z4980 u12 12) u76 76),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R Z1736 u33 33),Z6408,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2507 113),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1131,Z5422,Z1131,Z1131⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z6621 u40 40) u104 104),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,Z2755⟩,⟨⟨Z298,Z3854,Z298,Z298⟩,⟨Z1344,(R (R Z5815 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2222,(R Z6971 u88 88),Z2222,Z2222⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z508 u76 76),(R (R Z4909 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1500,(R Z6122 u88 88),Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R (R Z7376 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3209⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5000 u12 12) u76 76),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u39 Z1771 39),Z6446,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2532 49),(R (R Z7708 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3688,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1172,(R (R Z5503 u60 60) u124 124),Z1172,Z1172⟩,⟨Z2144,Z6676,Z2144,Z2144⟩,Z2781⟩,⟨⟨Z340,Z3882,Z340,Z340⟩,⟨Z1369,Z5980,Z1369,Z1369⟩,⟨Z2243,(R (R Z7014 u40 40) u104 104),Z2243,Z2243⟩,Z2990⟩,⟨⟨Z556,(R (R Z4927 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1533 93),Z6194,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7543 u40 40) u104 104),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3266⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5023 u12 12) u76 76),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1828,(R (R Z6504 u40 40) u104 104),Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z7748,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z970 84),(R (R Z5036 u12 12) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1841 u40 40),Z6528,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u49 Z2590 49),(R (R Z7773 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3719,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1195 u88 88) u95 95),Z5528,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2154,Z6696,Z2154,Z2154⟩,Z2786⟩,⟨⟨(R Z350 u103 103),Z3892,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1383,Z5994,Z1383,Z1383⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7099 u40 40) u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z562 u76 76),(R (R Z4933 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z6204 u40 40) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1870 u104 104),Z6562,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2651 u20 20),(R (R Z7805 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨(R Z1223 u20 20),Z5621,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2182,(R (R Z6810 u40 40) u104 104),Z2182,Z2182⟩,Z2828⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4758,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R Z1434 u12 12) u20 20),Z6046,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2306 45),(R (R Z7151 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3048 u124 124)⟩,⟨⟨Z717,(R (R Z4967 u12 12) u76 76),Z717,Z717⟩,⟨Z1628,(R (R Z6369 u40 40) u104 104),Z1628,Z1628⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7635 u40 40) u88 88) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1099,(R (R Z5219 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1969,Z6600,Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z7841,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,⟨Z1319,(R (R Z5747 u60 60) u124 124),Z1319,Z1319⟩,⟨Z2209,(R (R Z6862 u40 40) u104 104),Z2209,Z2209⟩,(R Z2861 u40 40)⟩,⟨⟨(R Z481 u12 12),(R (R Z4856 u60 60) u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1485 93),Z6088,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z7323,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3181⟩,⟨⟨(R u16 Z781 16),(R (R Z4987 u12 12) u76 76),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1752,(R (R Z6420 u40 40) u104 104),Z1752,Z1752⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7677 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),Z5439,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2083,Z6630,Z2083,Z2083⟩,Z2764⟩,⟨⟨(R u39 Z310 39),Z3866,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1353,(R (R Z5861 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2230,(R (R Z6984 u40 40) u104 104),Z2230,Z2230⟩,(R u113 Z2939 113)⟩,⟨⟨Z524,(R (R Z4915 u12 12) u76 76),Z524,Z524⟩,⟨(R u29 Z1506 29),Z6134,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3235⟩,⟨⟨(R u84 Z921 84),(R (R Z5006 u12 12) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R Z6464 u40 40) u88 88) u104 104),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2553 113),Z7732,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3505,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z988 u81 81),(R (R Z5041 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1848,Z6536,Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z7786,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3726,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1200 u95 95),Z5535,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2162,Z6706,Z2162,Z2162⟩,(R u39 Z2795 39)⟩,⟨⟨Z354,(R (R Z4737 u12 12) u76 76),Z354,Z354⟩,⟨Z1394,Z6014,Z1394,Z1394⟩,⟨Z2279,(R Z7117 u88 88),Z2279,Z2279⟩,Z3018⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4952 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),Z6231,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),(R (R Z7597 u40 40) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3284⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z5089,Z1042,Z1042⟩,⟨(R u109 Z1906 109),(R (R Z6570 u40 40) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,(R (R Z7809 u40 40) u104 104),Z2660,Z2660⟩⟩,⟨⟨Z270,Z3765,Z270,Z270⟩,⟨(R u29 Z1255 29),Z5648,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2186,Z6839,Z2186,Z2186⟩,(R Z2837 u103 103)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4800,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z6054 u88 88),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2313 109),(R (R Z7207 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z721 u80 80),(R (R Z4972 u12 12) u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1655 u80 80) u95 95),Z6378,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z7652 u40 40) u88 88) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1109,(R (R Z5304 u60 60) u124 124),Z1109,Z1109⟩,⟨(R Z1974 u104 104),(R (R Z6608 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2731⟩,⟨⟨Z291,Z3827,Z291,Z291⟩,⟨Z1327,Z5785,Z1327,Z1327⟩,⟨Z2213,(R Z6905 u88 88),Z2213,Z2213⟩,Z2871⟩,⟨⟨Z495,(R (R Z4898 u60 60) u124 124),Z495,Z495⟩,⟨(R u93 Z1493 93),Z6098,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z7352,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3198⟩,⟨⟨(R u16 Z791 16),(R (R Z4991 u12 12) u76 76),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1759 u97 97),Z6428,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2525 49),(R Z7685 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3675,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z5461 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u109 Z2116 109),Z6648,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2772⟩,⟨⟨(R u39 Z320 39),Z3875,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1357,(R (R Z5872 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2236,Z7004,Z2236,Z2236⟩,Z2965⟩,⟨⟨(R Z535 u12 12),(R (R Z4919 u12 12) u76 76),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1510 29),Z6154,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),(R (R Z7531 u40 40) u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3254⟩,⟨⟨Z926,(R (R Z5010 u12 12) u76 76),Z926,Z926⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6480 u88 88),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z7741 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1023 84),(R (R Z5045 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1858,Z6544,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R Z7797 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1209,Z5547,Z1209,Z1209⟩,⟨Z2171,Z6726,Z2171,Z2171⟩,Z2805⟩,⟨⟨Z359,(R (R Z4741 u12 12) u76 76),Z359,Z359⟩,⟨Z1401,Z6024,Z1401,Z1401⟩,⟨(R (R Z2293 u76 76) u124 124),Z7138,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3025⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4956 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R Z6262 u40 40) u104 104),Z1606,Z1606⟩,⟨(R u109 Z2424 109),(R (R Z7607 u40 40) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u40 40),Z6578,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u84 Z2667 84),(R (R Z7813 u40 40) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z276,Z3793,Z276,Z276⟩,⟨(R u93 Z1292 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2191,(R (R Z6848 u40 40) u104 104),Z2191,Z2191⟩,Z2841⟩,⟨⟨(R u65 Z440 65),(R (R Z4810 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1450 84),Z6066,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2317 109),Z7264,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z750,(R (R Z4977 u12 12) u76 76),Z750,Z750⟩,⟨Z1723,Z6388,Z1723,Z1723⟩,⟨(R u49 Z2496 49),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1119,Z5418,Z1119,Z1119⟩,⟨(R u39 Z1994 39),(R (R Z6616 u40 40) u104 104),(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z2749⟩,⟨⟨Z295,Z3847,Z295,Z295⟩,⟨Z1336,Z5800,Z1336,Z1336⟩,⟨Z2219,Z6950,Z2219,Z2219⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z505,(R (R Z4906 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1497 93),Z6114,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R (R Z7371 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3206⟩,⟨⟨(R u16 (R Z798 u12 12) 16),(R (R Z4997 u12 12) u76 76),(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨(R Z1763 u97 97),Z6440,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2529 49),(R (R Z7705 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3682,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1155,(R (R Z5478 u60 60) u124 124),Z1155,Z1155⟩,⟨(R Z2133 u97 97),Z6664,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2776⟩,⟨⟨Z331,Z3879,Z331,Z331⟩,⟨Z1364,Z5958,Z1364,Z1364⟩,⟨Z2240,(R (R Z7011 u40 40) u104 104),Z2240,Z2240⟩,Z2979⟩,⟨⟨Z551,(R (R Z4924 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1530 93),Z6178,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2381,(R (R Z7540 u40 40) u104 104),Z2381,Z2381⟩,(R Z3261 u95 95)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5019 u12 12) u76 76),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1822,Z6498,Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R (R Z7745 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨(R u84 Z1030 84),(R (R Z5049 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1865 u104 104),Z6554,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2626,(R (R Z7801 u40 40) u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),Z3739,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1216,(R (R Z5574 u60 60) u124 124),Z1216,Z1216⟩,⟨Z2176,Z6770,Z2176,Z2176⟩,Z2817⟩,⟨⟨(R u16 Z367 16),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1411 u95 95),Z6034,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2301 45),(R (R Z7147 u40 40) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3043⟩,⟨⟨Z696,(R (R Z4962 u12 12) u76 76),Z696,Z696⟩,⟨(R u16 Z1623 16),Z6286,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2456 u40 40),(R (R Z7611 u40 40) u104 104),(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,Z6590,Z1957,Z1957⟩,⟨Z2681,(R (R Z7817 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z283,Z3799,Z283,Z283⟩,⟨Z1307,Z5721,Z1307,Z1307⟩,⟨Z2203,(R (R Z6858 u40 40) u104 104),Z2203,Z2203⟩,Z2851⟩,⟨⟨Z455,(R (R Z4835 u60 60) u124 124),Z455,Z455⟩,⟨(R u29 Z1470 29),Z6078,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),(R (R Z7271 u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3158⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z4981 u12 12) u76 76),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R Z1737 u33 33),Z6412,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2508 113),(R (R (R Z7664 u40 40) u88 88) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,Z5427,Z1139,Z1139⟩,⟨(R (R u39 Z2000 39) u40 40),(R (R Z6622 u40 40) u104 104),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,Z2757⟩,⟨⟨Z299,Z3855,Z299,Z299⟩,⟨Z1345,(R (R Z5850 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2223,(R Z6973 u88 88),Z2223,Z2223⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z509 u76 76),(R (R Z4910 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1501 29),Z6126,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z7381,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3211⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5001 u12 12) u76 76),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u39 Z1772 39),(R Z6452 u88 88),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2549 113),(R (R Z7709 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3708,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1186,(R (R Z5506 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2145,Z6680,Z2145,Z2145⟩,Z2782⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,⟨Z1370,(R Z5982 u88 88),Z1370,Z1370⟩,⟨Z2244,(R (R Z7015 u40 40) u104 104),Z2244,Z2244⟩,Z2991⟩,⟨⟨Z557,(R (R Z4928 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1534 93),Z6196,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),(R (R Z7544 u40 40) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3267⟩,⟨⟨(R Z962 u17 17),(R (R Z5025 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1832,Z6508,Z1832,Z1832⟩,⟨(R u49 Z2586 49),(R (R Z7769 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z971 84),(R (R Z5038 u12 12) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1844 u40 40),Z6530,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2591 49),(R (R Z7774 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3721,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R Z5529 u60 60) u124 124),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2156,Z6698,Z2156,Z2156⟩,Z2787⟩,⟨⟨(R Z351 u103 103),(R (R Z4733 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1386,(R (R Z5998 u40 40) u104 104),Z1386,Z1386⟩,⟨(R (R Z2268 u12 12) u60 60),Z7106,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z563 u76 76),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1557 29),Z6210,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7577 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1871,Z6564,Z1871,Z1871⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7806 u40 40) u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z262,Z3761,Z262,Z262⟩,⟨(R Z1224 u20 20),Z5623,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2183,(R (R (R Z6821 u40 40) u88 88) u104 104),Z2183,Z2183⟩,(R Z2834 u103 103)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4765 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6048,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2309 45),Z7156,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z718 u80 80),(R (R Z4968 u12 12) u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1645,(R (R Z6370 u40 40) u104 104),Z1645,Z1645⟩,⟨(R Z2484 u80 80),(R Z7636 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z1102,(R (R Z5232 u60 60) u124 124),Z1102,Z1102⟩,⟨(R Z1971 u104 104),(R (R Z6602 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2714 113)⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨Z1321,(R (R Z5750 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2210,Z6863,Z2210,Z2210⟩,(R Z2864 u40 40)⟩,⟨⟨(R Z483 u12 12),(R (R Z4865 u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),Z6090,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R (R Z7324 u40 40) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3182⟩,⟨⟨(R u16 Z785 16),(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1753,Z6422,Z1753,Z1753⟩,⟨Z2522,(R Z7678 u88 88),Z2522,Z2522⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),Z5441,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2084 45),Z6632,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2768⟩,⟨⟨Z314,Z3868,Z314,Z314⟩,⟨Z1354,(R (R Z5863 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2232,Z6987,Z2232,Z2232⟩,Z2942⟩,⟨⟨Z531,(R (R Z4916 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1507 29),(R (R Z6138 u40 40) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),(R (R Z7514 u40 40) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3237⟩,⟨⟨(R u84 Z922 84),(R (R Z5007 u12 12) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6468 u88 88),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z7733 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),(R (R Z5042 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1852,(R (R Z6538 u40 40) u104 104),Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z7790,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3729,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1203,Z5538,Z1203,Z1203⟩,⟨Z2164,Z6708,Z2164,Z2164⟩,Z2796⟩,⟨⟨(R u16 Z355 16),(R (R Z4738 u12 12) u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1395,Z6016,Z1395,Z1395⟩,⟨(R Z2289 u124 124),(R (R Z7120 u40 40) u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4953 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z6242,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z7604,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3286 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3568,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z5093,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6572 u40 40) u104 104),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u84 Z2661 84),(R (R Z7810 u40 40) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z271,Z3767,Z271,Z271⟩,⟨(R u93 Z1281 93),Z5657,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R (R Z6840 u40 40) u104 104),Z2187,Z2187⟩,(R Z2838 u103 103)⟩,⟨⟨Z406,Z4802,Z406,Z406⟩,⟨Z1440,Z6058,Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z722,(R (R Z4973 u12 12) u76 76),Z722,Z722⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),Z6382,(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨(R u49 Z2490 49),(R Z7654 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,(R (R Z5307 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1975,(R (R Z6610 u40 40) u104 104),Z1975,Z1975⟩,Z2734⟩,⟨⟨Z292,Z3829,Z292,Z292⟩,⟨Z1329,(R (R Z5786 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2214,(R (R Z6909 u40 40) u104 104),Z2214,Z2214⟩,Z2877⟩,⟨⟨Z502,(R (R Z4901 u60 60) u124 124),Z502,Z502⟩,⟨(R u93 Z1494 93),Z6099,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R (R Z7354 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3199⟩,⟨⟨(R u16 Z792 16),(R (R Z4992 u12 12) u76 76),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1760 u97 97),Z6432,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2526 49),(R (R Z7689 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1149,Z5467,Z1149,Z1149⟩,⟨(R u109 Z2121 109),Z6656,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2773⟩,⟨⟨Z321,Z3876,Z321,Z321⟩,⟨Z1358,Z5883,Z1358,Z1358⟩,⟨Z2237,Z7008,Z2237,Z2237⟩,(R Z2967 u60 60)⟩,⟨⟨(R Z536 u12 12),(R (R Z4920 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1527 93),Z6156,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z7534,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3258⟩,⟨⟨Z927,(R (R Z5011 u12 12) u76 76),Z927,Z927⟩,⟨Z1818,(R Z6484 u88 88),Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R (R Z7742 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),(R (R Z5046 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1859,Z6546,Z1859,Z1859⟩,⟨(R u113 Z2615 113),(R (R Z7798 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3735,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1210,Z5550,Z1210,Z1210⟩,⟨Z2173,Z6743,Z2173,Z2173⟩,(R u39 Z2807 39)⟩,⟨⟨(R u16 Z361 16),(R (R Z4742 u12 12) u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1406,Z6026,Z1406,Z1406⟩,⟨(R (R Z2294 u76 76) u124 124),Z7144,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3037⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4957 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u16 Z1616 16),(R (R Z6264 u40 40) u104 104),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2433 u103 103),(R (R Z7608 u40 40) u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u40 40),Z6580,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u84 Z2670 84),(R (R Z7814 u40 40) u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z277,Z3794,Z277,Z277⟩,⟨(R u93 Z1293 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z6849,Z2197,Z2197⟩,Z2844⟩,⟨⟨(R u65 Z441 65),Z4815,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z6070 u40 40) u104 104),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2318 109),(R (R Z7266 u40 40) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z768,(R (R Z4978 u12 12) u76 76),Z768,Z768⟩,⟨(R Z1734 u33 33),(R Z6404 u88 88),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1120,Z5420,Z1120,Z1120⟩,⟨(R u39 Z1996 39),(R (R Z6618 u40 40) u104 104),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2750⟩,⟨⟨Z296,Z3849,Z296,Z296⟩,⟨Z1337,(R (R Z5804 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2220,(R (R Z6951 u40 40) u104 104),Z2220,Z2220⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R Z506 u76 76),(R (R Z4907 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1498 93),Z6118,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R (R Z7372 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3207⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R (R Z4998 u12 12) u76 76),(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨Z1765,Z6442,Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R (R Z7706 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3373⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3683,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1158,(R (R Z5491 u60 60) u124 124),Z1158,Z1158⟩,⟨Z2136,Z6666,Z2136,Z2136⟩,Z2777⟩,⟨⟨Z332,Z3880,Z332,Z332⟩,⟨Z1367,Z5962,Z1367,Z1367⟩,⟨Z2241,(R (R Z7012 u40 40) u104 104),Z2241,Z2241⟩,Z2982⟩,⟨⟨Z554,(R (R Z4925 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1531 93),Z6182,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R (R Z7541 u40 40) u104 104),Z2382,Z2382⟩,(R Z3263 u95 95)⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z5020 u12 12) u76 76),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1826,Z6500,Z1826,Z1826⟩,⟨(R u49 Z2577 49),(R (R Z7746 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3542,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1031 84),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1866 u104 104),Z6556,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2628,(R (R Z7802 u40 40) u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1217,Z5576,Z1217,Z1217⟩,⟨Z2177,(R (R Z6771 u40 40) u104 104),Z2177,Z2177⟩,Z2818⟩,⟨⟨(R u16 Z370 16),(R (R Z4749 u12 12) u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1412 u95 95),Z6036,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2302 45),(R (R Z7148 u40 40) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3044⟩,⟨⟨Z714,(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),Z714,Z714⟩,⟨Z1624,Z6362,Z1624,Z1624⟩,⟨Z2467,Z7622,Z2467,Z2467⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1091 u81 81),(R (R Z5191 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1960,Z6592,Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z7830,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z284,Z3800,Z284,Z284⟩,⟨Z1315,(R (R Z5735 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2205,(R (R Z6859 u40 40) u104 104),Z2205,Z2205⟩,Z2853⟩,⟨⟨Z459,Z4849,Z459,Z459⟩,⟨(R u29 Z1475 29),Z6082,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),Z7277,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3169⟩,⟨⟨(R Z776 u95 95),(R (R Z4982 u12 12) u76 76),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1749,Z6414,Z1749,Z1749⟩,⟨(R u113 Z2511 113),(R (R (R Z7665 u40 40) u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,(R (R Z5428 u60 60) u124 124),Z1140,Z1140⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z6624 u40 40) u104 104),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z2760⟩,⟨⟨Z300,Z3856,Z300,Z300⟩,⟨Z1347,(R (R Z5854 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2224,(R (R (R Z6974 u40 40) u88 88) u104 104),Z2224,Z2224⟩,(R u113 Z2928 113)⟩,⟨⟨Z510,(R (R Z4911 u12 12) u76 76),Z510,Z510⟩,⟨(R u29 Z1502 29),Z6128,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),(R (R Z7493 u40 40) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3216⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5002 u12 12) u76 76),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u39 Z1783 39),(R Z6456 u88 88),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2550 113),(R (R Z7710 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3413⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3710,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1187,(R (R Z5507 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2150,Z6690,Z2150,Z2150⟩,Z2783⟩,⟨⟨Z347,Z3884,Z347,Z347⟩,⟨Z1374,(R Z5984 u88 88),Z1374,Z1374⟩,⟨Z2247,(R (R Z7045 u40 40) u104 104),Z2247,Z2247⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z559 u76 76),(R (R Z4930 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1535 93),Z6198,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),(R (R Z7545 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3268⟩,⟨⟨(R u84 Z967 84),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1833,Z6512,Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R (R Z7770 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31623 ok31623)
